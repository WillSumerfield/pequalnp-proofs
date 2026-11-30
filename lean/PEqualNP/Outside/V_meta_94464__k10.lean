import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94464__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (6672531757933644783235625950696134007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [9, 8]⟩,
    ⟨.and, [0, 10]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [2, 13]⟩,
    ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩], 16⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 10 :=
  ⟨witness, witness_fan, by decide, witness_eval⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem getD_append_le {w₁ w₂ : List Bool} {b₁ b₂ : Bool}
    (hlen : w₁.length = w₂.length)
    (hw : ∀ i, w₁.getD i false = true → w₂.getD i false = true)
    (hb : b₁ = true → b₂ = true) :
    ∀ i, (w₁ ++ [b₁]).getD i false = true → (w₂ ++ [b₂]).getD i false = true := by
  intro i hi
  by_cases hlt : i < w₁.length
  · have hlt2 : i < w₂.length := hlen ▸ hlt
    rw [List.getD_append _ _ _ _ hlt] at hi
    rw [List.getD_append _ _ _ _ hlt2]
    exact hw i hi
  · by_cases heq : i = w₁.length
    · subst heq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
      rw [hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact hb hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      cases hi

private theorem mono_op (op : GateOp) (hop : op = .and ∨ op = .or) (ins : List ℕ)
    (w₁ w₂ : List Bool) (hw : ∀ i, w₁.getD i false = true → w₂.getD i false = true) :
    op.eval (ins.map fun i => w₁.getD i false) = true →
      op.eval (ins.map fun i => w₂.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro h b ⟨i, hi, hb⟩
    rw [← hb]
    exact hw i (h (w₁.getD i false) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨w₂.getD i false, ⟨i, hi, rfl⟩, hw i hb⟩

private theorem mono_foldl (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    ∀ w₁ w₂ : List Bool, w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (gs.foldl step w₁).getD i false = true →
        (gs.foldl step w₂).getD i false = true := by
  induction gs with
  | nil => intro w₁ w₂ _ hw i hi; exact hw i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hw i hi
    simp only [List.foldl_cons] at hi ⊢
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')) (step w₁ g) (step w₂ g)
    · simp [step, hlen]
    · exact getD_append_le hlen hw (mono_op g.op (hmono g (by simp)) g.inputs w₁ w₂ hw)
    · exact hi

theorem has_not_gate (C : Circuit) (hF : FanInTwo C)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra hno
  push Not at hno
  have hmono : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases (hF g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno g hg h).elim
  have h0 : target (fun _ => false) = true := by decide +kernel
  have h1 : target (fun _ => true) = false := by decide +kernel
  have hev0 : C.eval (List.ofFn (fun _ : Fin 7 => false)) = true := by rw [he]; exact h0
  have hev1 : C.eval (List.ofFn (fun _ : Fin 7 => true)) = false := by rw [he]; exact h1
  have hle := mono_foldl C.gates hmono
    (List.ofFn (fun _ : Fin 7 => false)) (List.ofFn (fun _ : Fin 7 => true))
    (by simp) (by
      intro i hi
      by_cases h : i < 7
      · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_ofFn] at hi
        cases hi
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
        cases hi) C.output hev0
  change C.eval (List.ofFn (fun _ : Fin 7 => true)) = true at hle
  rw [hev1] at hle
  cases hle

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 7) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 7) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 7) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

inductive Prog : Set F → F → ℕ → Prop where
  | done {s f} (h : Av s f) : Prog s f 0
  | gate {s f a b k} (t : Bool) (ha : Av s a) (hb : Av s b)
      (tail : Prog (insert (comb t a b) s) f k) : Prog s f (k + 1)

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem restrict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction p with
  | done h => exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smp_av h' h⟩
  | @gate s f a b k tag ha hb tail ih =>
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

def stock : Set F := Set.range fun (i : Fin 7) (x : X) => x i

theorem stock_smp (i c) : ∀ u ∈ stock, Smp i c u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨c, by funext x; simp [rs]⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (stock_smp i c) h
  have := t j q
  omega

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (rd_av hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, .gate t ha hb p⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl


namespace CoreSigned

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

end CoreSigned

namespace SignedProjection
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Zero β]

def avail (pin : α → β) (S : Finset α) := (S.image pin).erase 0
def lost (pin : α → β) (S : Finset α) := (S.filter fun x => pin x = 0).card

theorem avail_mem (pin : α → β) {S : Finset α} {x : β} :
    x ∈ avail pin S ↔ x ≠ 0 ∧ ∃ a ∈ S, pin a = x := by simp [avail]

theorem avail_mono (pin : α → β) {S T : Finset α} (h : S ⊆ T) : avail pin S ⊆ avail pin T := by
  intro y hy
  obtain ⟨hn,x,hx,rfl⟩ := (avail_mem pin).mp hy
  exact (avail_mem pin).mpr ⟨hn,x,h hx,rfl⟩

theorem avail_cases (pin : α → β) {S : Finset α} {c : α} {x : β} (h : x ∈ avail pin (insert c S)) :
    x = pin c ∨ x ∈ avail pin S := by
  obtain ⟨hn,y,hy,rfl⟩ := (avail_mem pin).mp h
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact Or.inl rfl
  · exact Or.inr ((avail_mem pin).mpr ⟨hn,y,hy,rfl⟩)

theorem lost_insert (pin : α → β) (c : α) (S : Finset α) :
    lost pin (insert c S) = lost pin S + (if pin c = 0 ∧ c ∉ S then 1 else 0) := by
  by_cases mem : c ∈ S
  · rw [Finset.insert_eq_of_mem mem,ite_eq_right (fun q => q.2 mem),Nat.add_zero]
  · by_cases h : pin c = 0
    · rw [ite_eq_left ⟨h,mem⟩]
      unfold lost
      rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      exact fun q => mem (Finset.mem_filter.mp q).1
    · rw [ite_eq_right (fun q => h q.1),Nat.add_zero]
      unfold lost
      rw [Finset.filter_insert,ite_eq_right h]

theorem projected (pin : α → β) (ops : α → α → Finset α) (ops2 : β → β → Finset β) (goal : α)
    (hgoal : pin goal ≠ 0)
    (maps : ∀ {a b c}, c ∈ ops a b → pin c ∈ ops2 (pin a) (pin b))
    (idA : ∀ {a b c}, c ∈ ops2 a b → a = 0 → c = 0 ∨ c = b)
    (idB : ∀ {a b c}, c ∈ ops2 a b → b = 0 → c = 0 ∨ c = a)
    (idS : ∀ {a b c}, c ∈ ops2 a b → a = b → c = 0 ∨ c = b)
    {k : Nat} {S : Finset α} (h : CoreSigned.live ops goal k S) :
    ∃ j, j + lost pin S ≤ k ∧ ∃ T ⊆ avail pin S, CoreSigned.live ops2 (pin goal) j T := by
  induction k generalizing S with
  | zero =>
    change S = {goal} at h
    subst S
    exact ⟨0,by simp [lost,hgoal],{(pin goal)},by simp [avail,hgoal],rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,_,b,_,ne,c,op,fresh,U,rfl,tail⟩
    · obtain ⟨j,hj,ws,sub,hws⟩ := ih skip
      exact ⟨j,by omega,ws,sub,hws⟩
    let prev := insert a (insert b U)
    have cnew : c ∉ U := fun h => fresh (by simp [h])
    have repr := maps op
    obtain ⟨j,limit,T,sub,path⟩ := ih tail
    have both (ha : pin a = 0) (hb : pin b = 0) : pin c = 0 := by
      exact (idA repr ha).elim id (fun e => e.trans hb)
    have skipcost : lost pin prev ≤ lost pin (insert c U) + 1 := by
      simp only [prev,lost_insert]
      split_ifs <;> grind
    have liftU : avail pin U ⊆ avail pin prev := avail_mono pin (by intro u hu; simp [prev,hu])
    by_cases useful : pin c ∈ T ∧ pin c ∉ avail pin prev
    · have nz := ((avail_mem pin).mp (sub useful.1)).1
      have df (v : α) (hv : v ∈ prev) : pin c ≠ pin v := by
        intro e
        exact useful.2 ((avail_mem pin).mpr ⟨nz,v,hv,e.symm⟩)
      have da := df a (by simp [prev])
      have db := df b (by simp [prev])
      have ha : pin a ≠ 0 := fun e => (idA repr e).elim nz db
      have hb : pin b ≠ 0 := fun e => (idB repr e).elim nz da
      have distinct : pin a ≠ pin b := fun e => (idS repr e).elim nz db
      have vcost : lost pin prev ≤ lost pin (insert c U) := by
        simp only [prev,lost_insert]
        split_ifs <;> grind
      let V := T.erase (pin c)
      have old (v : β) (hv : v ∈ V) : v ∈ avail pin U :=
        (avail_cases pin (sub (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
      let B := insert (pin a) (insert (pin b) V)
      refine ⟨j+1,by change j+1+lost pin prev ≤ k+1; omega,B,?_,Or.inr ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨ha,a,by simp,rfl⟩
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨hb,b,by simp,rfl⟩
        exact liftU (old _ hv)
      · refine ⟨pin a,by simp [B],pin b,by simp [B],distinct,pin c,?_,?_,V,rfl,?_⟩
        · exact repr
        · simp [B,V,da,db]
        · rwa [show insert (pin c) V = T from Finset.insert_erase useful.1]
    · refine ⟨j,by change j+lost pin prev ≤ k+1; omega,T,?_,path⟩
      intro v hv
      rcases avail_cases pin (sub hv) with rfl|old
      · by_contra miss
        exact useful ⟨hv,miss⟩
      · exact liftU old

end SignedProjection

namespace SignedProjection
variable {n : Nat}

def signedOps (a b : BitVec n) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a].toFinset

theorem zero_left {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = 0) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

theorem zero_right {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : b = 0) : c = 0 ∨ c = a := by
  subst b
  simpa [signedOps,or_comm] using h

theorem equal_inputs {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = b) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

def signedPin (mask : BitVec n) (base : Fin n) (x : BitVec n) : BitVec n :=
  (if x[base.val] then ~~~x else x) &&& mask

theorem masked_ops (m : BitVec n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    c &&& m ∈ signedOps (a &&& m) (b &&& m) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl
  · left; ext i h; simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · right;left; ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> simp
  · right;right;left; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide
  · right;right;right; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide

def polarity (b : Bool) (x : BitVec n) := if b then ~~~x else x

theorem polarity_ops (i : Fin n) {a b z : BitVec n} (h : z ∈ signedOps a b) :
    polarity (z[i.val]) z ∈ signedOps (polarity (a[i.val]) a) (polarity (b[i.val]) b) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not] <;>
    cases a[i.val] <;> cases b[i.val] <;>
    simp [polarity,BitVec.not_and,BitVec.not_or,BitVec.and_comm,BitVec.or_comm]

theorem signedPin_ops (m : BitVec n) (i : Fin n) {a b z : BitVec n} (h : z ∈ signedOps a b) :
    signedPin m i z ∈ signedOps (signedPin m i a) (signedPin m i b) :=
  masked_ops m (polarity_ops i h)

theorem live_build {α : Type} [DecidableEq α] {ops : α → α → Finset α} {goal : α}
    {k : Nat} {S V : Finset α} (h : CoreSigned.live ops goal k S) (sub : S ⊆ V) :
    CoreSigned.build ops goal k V := by
  induction k generalizing S V with
  | zero => change S = {goal} at h; subst S; exact sub (Finset.mem_singleton_self _)
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,ne,c,opc,_,rest,eq,tail⟩
    · exact Or.inl (ih skip sub)
    · refine Or.inr ⟨a,sub ha,b,sub hb,ne,c,opc,ih tail ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hr
      · simp
      · exact Finset.mem_insert_of_mem (sub (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))

end SignedProjection

namespace SignedProjection
variable {α : Type} [DecidableEq α]

def generated (ops : α → α → Finset α) (stock : Finset α) : List (α × α × α) → Finset α → Prop
  | [], result => stock = result
  | (a,b,w) :: rest, result =>
    a ∈ stock ∧ b ∈ stock ∧ a ≠ b ∧ w ∈ ops a b ∧ generated ops (insert w stock) rest result

theorem extend_generated {ops : α → α → Finset α} {goal : α} {stock result : Finset α}
    {recipe : List (α × α × α)} {k : ℕ}
    (h : generated ops stock recipe result) (tail : CoreSigned.build ops goal k result) :
    CoreSigned.build ops goal (k + recipe.length) stock := by
  induction recipe generalizing stock with
  | nil => change stock = result at h; simpa [h] using tail
  | cons step rest ih =>
    obtain ⟨a,b,w⟩ := step
    rcases h with ⟨ha,hb,hn,ho,hrest⟩
    change CoreSigned.build ops goal (k+rest.length+1) stock
    exact Or.inr ⟨a,ha,b,hb,hn,w,ho,ih hrest⟩

theorem pad_build {ops : α → α → Finset α} {goal : α} {S : Finset α} {a b : Nat}
    (le : a ≤ b) (ha : CoreSigned.build ops goal a S) : CoreSigned.build ops goal b S := by
  induction le with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

end SignedProjection

namespace SignedProjection
variable {n : Nat}

theorem exclude_cut (m : BitVec n) (i : Fin n) (goal : BitVec n) (k cap : ℕ)
    (S A U : Finset (BitVec n)) (recipes : List (BitVec n × BitVec n × BitVec n))
    (nonzero : signedPin m i goal ≠ 0)
    (bound : ¬ CoreSigned.build signedOps (signedPin m i goal) cap A)
    (regen : generated signedOps A recipes U) (sub : avail (signedPin m i) S ⊆ U)
    (budget : recipes.length + k ≤ cap + lost (signedPin m i) S) :
    ¬ CoreSigned.live signedOps goal k S := by
  intro h
  obtain ⟨j, hj, T, ht, path⟩ := projected (signedPin m i) signedOps signedOps goal nonzero
    (signedPin_ops m i) zero_left zero_right equal_inputs h
  have localRun := live_build path (ht.trans sub)
  exact bound (pad_build (by omega) (extend_generated regen localRun))

end SignedProjection


namespace SignedProjection
open CoreSigned (live build first_live live_card pairs pick_two live_separates)

abbrev Word := BitVec 32
def signedList (a b : Word) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
theorem ops_swap (a b : Word) : signedOps a b = signedOps b a := by
  ext z
  simp only [signedOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto
def keepChoices (a b : Word) (r : List Word) : List (List Word) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Word} {a b : Word} {needed : Finset Word}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : Word} {ws : List Word} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : Word) : List Word → List Word
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List Word) := ws.foldr insertW []

theorem insertW_perm (v : Word) (ws : List Word) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List Word) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

theorem perm_set {u v : List Word} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

def children (k : Nat) (ws : List Word) : List (List Word) :=
  (pairs ws).flatMap fun (a,b,r) => (signedList a b).flatMap fun z =>
    if z ∈ ws then [] else
      (keepChoices a b r).filterMap fun kept =>
        if kept.length ≤ k then some (ordered (z :: kept)) else none

theorem zero_prune {goal : Word} (nz : goal ≠ 0) {k : Nat} {S : Finset Word}
    (h : live signedOps goal k S) : ∃ j ≤ k, ∃ T ⊆ S.erase 0, live signedOps goal j T := by
  obtain ⟨j,le,T,sub,path⟩ := projected id signedOps signedOps goal nz (fun q => q)
    zero_left zero_right equal_inputs h
  refine ⟨j,by omega,T,?_,path⟩
  simpa [avail] using sub

theorem step_no (goal : Word) (n : Nat) (ws : List Word) (hn : ws.Nodup)
    (done_ : ws ≠ [goal])
    (children_ : ∀ qs ∈ children n ws, ¬ live signedOps goal n qs.toFinset)
    : ¬ live signedOps goal (n+1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact done_ (singleton_list hn done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : Word} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ signedOps a b) : False := by
    obtain ⟨kept,hkeep,hnk,hfin⟩ := recover_kept hp hn hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
    have hraw : live signedOps goal n (z :: kept).toFinset := by simpa [hfin] using tail
    have hc := live_card hraw
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
    have hzws : z ∉ ws := by simpa using hout
    have hp' := ordered_perm (z :: kept)
    have mem : ordered (z :: kept) ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          ordered (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (ordered (z :: kept)) else none))
    exact children_ _ mem ((perm_set hp').symm ▸ hraw)
  rcases hm with direct|swap
  · exact go hp direct hs hz
  · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
end SignedProjection

namespace SignedProjection
abbrev V32 := BitVec 32

def bitAt (w : V32) (n : Nat) := w.getLsbD n
def mismatch (g : V32) (ws : List V32) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V32} {ws : List V32} {p q : Nat} (pp : p < 32) (qq : q < 32)
    (cert : mismatch g ws p q = true) (k : ℕ) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  intro h
  have parts := Bool.and_eq_true_iff.mp cert
  let D : V32 → Prop := fun w => bitAt w p ≠ bitAt w q
  have dg : D g := by simpa [D] using parts.1
  have hop (a b : V32) (z : V32) (hz : z ∈ signedOps a b) (dz : D z) : D a ∨ D b := by
    by_contra! fail
    apply dz
    obtain ⟨ea,eb⟩ := fail
    simp only [D, not_not] at ea eb
    change bitAt a p = bitAt a q at ea
    change bitAt b p = bitAt b q at eb
    simp only [signedOps, List.mem_toFinset,List.mem_cons, List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>
      simpa only [bitAt, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
        pp,qq,decide_true, Bool.true_and, show a.getLsbD p = a.getLsbD q from ea,
        show b.getLsbD p = b.getLsbD q from eb]
  obtain ⟨x,hx,dx⟩ := CoreSigned.live_separates D dg hop h
  exact dx (beq_iff_eq.mp (List.all_eq_true.mp parts.2 x (List.mem_toFinset.mp hx)))

end SignedProjection

namespace SignedProjection
abbrev View := Word × Fin 32 × Word × List Word × Nat × (Nat → Nat)
abbrev Node := Nat × Nat × List Word × (Nat → Nat)
def vm (v : View) := v.1
def va (v : View) := v.2.1
def vg (v : View) := v.2.2.1
def vs (v : View) := v.2.2.2.1
def vk (v : View) := v.2.2.2.2.1
def vh (v : View) := v.2.2.2.2.2
def nv (a : Node) := a.1
def nk (a : Node) := a.2.1
def ns (a : Node) := a.2.2.1
def nh (a : Node) := a.2.2.2

def recipeRun : Nat → Nat → List Word → Option (List (Word × Word × Word) × List Word)
  | 0, code, ws => if code = 1 then some ([],ws) else none
  | fuel+1, code, ws => if code = 1 then some ([],ws) else
    let i := code % 16
    let j := (code / 16) % 16
    let o := (code / 256) % 4
    match ws[i]?, ws[j]? with
    | some a, some b => if a = b then none else
      let w := (signedList a b).getD o 0
      match recipeRun fuel (code / 1024) (ws++[w]) with
      | some (rs,ws') => some ((a,b,w)::rs,ws')
      | none => none
    | _,_ => none

theorem recipeRun_sound (fuel code : Nat) (ws : List Word) {rs out}
    (h : recipeRun fuel code ws = some (rs,out)) :
    generated signedOps ws.toFinset rs out.toFinset := by
  induction fuel generalizing code ws rs out with
  | zero =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    · contradiction
  | succ k ih =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    split at h <;> try contradiction
    rename_i a b ha hb
    split at h <;> try contradiction
    rename_i ne
    split at h <;> try contradiction
    rename_i tail end_ ht
    cases h
    set r := (code / 256) % 4
    let w := (signedList a b).getD r 0
    change a ∈ ws.toFinset ∧ b ∈ ws.toFinset ∧ a ≠ b ∧ w ∈ signedOps a b ∧ _
    refine ⟨List.mem_toFinset.mpr (List.mem_of_getElem? ha),
      List.mem_toFinset.mpr (List.mem_of_getElem? hb),ne,?_,?_⟩
    · have hr : r < 4 := Nat.mod_lt _ (by decide)
      change w ∈ (signedList a b).toFinset
      simp only [List.mem_toFinset]
      have hr' : r < (signedList a b).length := by simpa [signedList] using hr
      simpa [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'] using
        (List.getElem_mem (l := signedList a b) (i := r) hr')
    · have eq : (ws++[w]).toFinset = insert w ws.toFinset := by
        ext x
        simp [or_comm]
      rw [← eq]
      exact ih _ _ ht

def ViewOK (v : View) := ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset

def cutOK (v : View) (g : Word) (k : Nat) (ws : List Word) (recipe : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 recipe (vs v) with
    | none => false
    | some (rs,out) =>
      decide (avail p ws.toFinset ⊆ out.toFinset) &&
      decide (rs.length+k ≤ vk v + lost p ws.toFinset)

theorem cutOK_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {recipe : Nat}
    (hv : ViewOK v) (hc : cutOK v g k ws recipe = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [cutOK] at hc
  split at hc <;> try contradiction
  rename_i ok
  split at hc <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp hc
  have good : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using ok
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs good.2
    (good.1 ▸ hv) (recipeRun_sound _ _ _ hr) (of_decide_eq_true parts.1)
    (of_decide_eq_true parts.2)

end SignedProjection

namespace SignedProjection.Fast
abbrev Table (α : Type) := Nat × (Nat → Option α)
def get {α : Type} (t : Table α) (i : Nat) : Option α := if i < t.1 then t.2 i else none

def checkHint (views : Table View) (nodes : Table Node) (vID : Nat) (g : Word)
    (k : Nat) (ws : List Word) (hint : Nat) : Bool :=
  let val := hint/4
  match hint % 4 with
  | 0 => mismatch g ws (val % 32) ((val/32)%32)
  | 1 => match (get nodes val) with
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws)
    | none => false
  | 2 =>
    let j := val % 1024
    if j < vID then
      match (get views j) with
      | some v => cutOK v g k ws (val/1024)
      | none => false
    else false
  | _ => (k == 0 && ws.toFinset != {g}) || decide (k+1 < ws.toFinset.card)

theorem checkHint_sound {views : Table View} {nodes : Table Node} {vID : Nat} {g : Word}
    {k : Nat} {ws : List Word} {h : Nat}
    (known : ∀ i < vID, ∀ v, (get views i) = some v → ViewOK v)
    (closed : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps g k (ns a).toFinset)
    (ok : checkHint views nodes vID g k ws h = true) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [checkHint] at ok
  split at ok
  · exact mismatch_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ok k
  · split at ok <;> try contradiction
    rename_i a ha
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.2 ▸ closed _ a ha ok.1.1 ok.1.2
  · split at ok <;> try contradiction
    rename_i lt
    split at ok <;> try contradiction
    rename_i v hv
    exact cutOK_sound (known _ lt _ hv) ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
    intro h
    rcases ok with ⟨rfl,ne⟩|wide
    · exact ne h
    · exact (Nat.not_lt_of_ge (CoreSigned.live_card h)) wide

def scanFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, x::xs => f i x && scanFrom f (i+1) xs

theorem scanFrom_sound {α : Type} (f : Nat → α → Bool) {i : Nat} {xs : List α}
    (ok : scanFrom f i xs = true) {x : α} (hx : x ∈ xs) : ∃ j, f j x = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨_,parts.1⟩
    · exact ih parts.2 hm

def evalNode (views : Table View) (nodes : Table Node) (a : Node) : Bool :=
  match (get views (nv a)) with
  | none => false
  | some v => decide (ns a).Nodup && (ns a != [vg v]) &&
    match nk a with
    | 0 => true
    | k+1 => scanFrom (fun i ws => checkHint views nodes (nv a) (vg v) k ws (nh a i)) 0
               (children k (ns a))

def evalRoot (views : Table View) (nodes : Table Node) (i : Nat) (v : View) : Bool :=
  scanFrom (fun q ws => checkHint views nodes i (vg v) (vk v) ws (vh v q)) 0 (vs v).sublists

theorem view_from_earlier (views : Table View) (nodes : Table Node) (vID : Nat) (v : View)
    (hv : (get views vID) = some v)
    (earlier : ∀ i < vID, ∀ w, (get views i) = some w → ViewOK w)
    (hroots : evalRoot views nodes vID v = true)
    (hnodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true) :
    ViewOK v := by
  have closed (k : Nat) : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps (vg v) k (ns a).toFinset := by
    induction k with
    | zero =>
      intro i a found owner fuel h
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      exact ok.2 (singleton_list ok.1 h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      apply step_no _ _ _ ok.1.1 ok.1.2
      intro ws hm
      obtain ⟨j,good⟩ := scanFrom_sound _ ok.2 hm
      exact checkHint_sound earlier ih good
  intro build_
  classical
  obtain ⟨S, sub, path⟩ := CoreSigned.compress build_
  let ws := (vs v).filter (· ∈ S)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  obtain ⟨q,hq⟩ := scanFrom_sound _ hroots (show ws ∈ (vs v).sublists from
    List.mem_sublists.mpr (List.filter_sublist ..))
  exact checkHint_sound earlier (closed _) hq (eq.symm ▸ path)

theorem whole_sound (views : Table View) (nodes : Table Node)
    (allRoots : ∀ (i : Nat) (v : View), (get views i) = some v → evalRoot views nodes i v = true)
    (allNodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true)
    (i : Nat) (v : View) (hv : (get views i) = some v) : ViewOK v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih => exact view_from_earlier views nodes i v hv ih (allRoots i v hv) allNodes

def checkRootAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get views i) with
  | some v => evalRoot views nodes i v
  | none => true

def checkNodeAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get nodes i) with
  | some a => evalNode views nodes a
  | none => true

def passBlock (check : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => passBlock check start n && check (start+n)

theorem block_at (check : Nat → Bool) {s n i} (ok : passBlock check s n = true)
    (lo : s ≤ i) (hi : i < s+n) : check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    by_cases lt : i < s+n
    · exact ih parts.1 lt
    · have eq : i = s+n := by omega
      exact eq ▸ parts.2

theorem merge_blocks {c : Nat → Bool} {s a b : Nat} (x : passBlock c s a = true)
    (y : passBlock c (s+a) b = true) : passBlock c s (a+b) = true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    have parts := Bool.and_eq_true_iff.mp y
    change passBlock c s (a+b) && c (s+(a+b)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih parts.1,by simpa [Nat.add_assoc] using parts.2⟩

theorem certified_view (views : Table View) (nodes : Table Node)
    (roots : passBlock (checkRootAt views nodes) 0 views.1 = true)
    (states : passBlock (checkNodeAt views nodes) 0 nodes.1 = true)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := block_at _ roots (i := j) (Nat.zero_le _) (by omega)
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := block_at _ states (i := j) (Nat.zero_le _) (by omega)
    simpa [checkNodeAt,ha] using ok

end SignedProjection.Fast


namespace SignedProjection
def labelsBlock0 : Array Nat := #[
  1,
  5,
  9,
  13,
  17,
  21,
  25,
  29,
  33,
  37,
  41,
  45,
  49,
  53,
  57,
  61
]
def labelsBlock1 : Array Nat := #[
  65,
  69,
  73,
  77,
  81,
  85,
  89,
  93,
  97,
  101,
  105,
  109,
  113,
  117,
  121,
  125
]
def labelsBlock2 : Array Nat := #[
  129,
  133,
  137,
  141,
  145,
  149,
  153,
  157,
  161,
  165,
  169,
  173,
  177,
  181,
  185,
  189
]
def labelsBlock3 : Array Nat := #[
  193,
  197,
  201,
  205,
  209,
  213,
  217,
  221,
  225,
  229,
  233,
  237,
  241,
  245,
  249,
  253
]
def labelsBlock4 : Array Nat := #[
  257,
  261,
  265,
  269,
  273,
  277,
  281,
  285,
  289,
  293,
  297,
  301,
  305,
  309,
  313,
  317
]
def labelsBlock5 : Array Nat := #[
  321,
  325,
  329,
  333,
  337,
  341,
  345,
  349,
  353,
  357,
  361,
  365,
  369,
  373,
  377,
  381
]
def labelsBlock6 : Array Nat := #[
  384,
  385,
  388,
  389,
  392,
  393,
  397,
  400,
  401,
  404,
  405,
  408,
  409,
  413,
  416,
  417
]
def labelsBlock7 : Array Nat := #[
  420,
  421,
  424,
  425,
  429,
  433,
  437,
  441,
  445,
  449,
  452,
  453,
  456,
  457,
  461,
  465
]
def labelsBlock8 : Array Nat := #[
  469,
  473,
  477,
  481,
  485,
  489,
  493,
  497,
  501,
  505,
  509,
  513,
  517,
  521,
  525,
  529
]
def labelsBlock9 : Array Nat := #[
  533,
  537,
  541,
  545,
  549,
  553,
  557,
  561,
  565,
  569,
  573,
  577,
  581,
  585,
  589,
  593
]
def labelsBlock10 : Array Nat := #[
  597,
  601,
  605,
  609,
  613,
  617,
  621,
  625,
  629,
  633,
  637,
  641,
  645,
  649,
  653,
  657
]
def labelsBlock11 : Array Nat := #[
  661,
  665,
  669,
  673,
  677,
  681,
  685,
  689,
  900,
  904,
  916,
  920,
  928,
  932,
  936,
  960
]
def labelsBlock12 : Array Nat := #[
  964,
  968,
  980,
  1412,
  1416,
  1424,
  1432,
  1444,
  1448,
  1472,
  1476,
  1480,
  1492,
  1536,
  1552,
  1556
]
def labelsBlock13 : Array Nat := #[
  1560,
  1568,
  1572,
  1576,
  1580,
  1604,
  1608,
  1616,
  1632,
  1680,
  1684,
  1688,
  1700,
  1704,
  1712,
  1728
]
def labelsBlock14 : Array Nat := #[
  1732,
  1736,
  1744,
  1748,
  1816,
  1824,
  1828,
  1832,
  1844,
  1856,
  1860,
  1864,
  1872,
  1876,
  1944,
  1956
]
def labelsBlock15 : Array Nat := #[
  1972,
  1976,
  1988,
  1992,
  2436,
  2440,
  2456,
  2468,
  2500,
  2504,
  2824,
  2832,
  2840,
  2848,
  2856,
  2880
]
def labelsBlock16 : Array Nat := #[
  2884,
  2888,
  2896,
  2900,
  2912,
  2920,
  2968,
  3012,
  3028,
  3048,
  3204,
  3236,
  3240,
  3264,
  3268,
  3272
]
def labelsBlock17 : Array Nat := #[
  3280,
  3284,
  3296,
  3304,
  3528,
  3664,
  3680,
  3792,
  3936,
  4098,
  4102,
  4106,
  4110,
  4114,
  4118
]
def labelsGet (i : Nat) : Option Nat :=
  if i < 144 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          labelsBlock0[(i - 0)]?
        else
          labelsBlock1[(i - 16)]?
      else
        if i < 48 then
          labelsBlock2[(i - 32)]?
        else
          labelsBlock3[(i - 48)]?
    else
      if i < 96 then
        if i < 80 then
          labelsBlock4[(i - 64)]?
        else
          labelsBlock5[(i - 80)]?
      else
        if i < 112 then
          labelsBlock6[(i - 96)]?
        else
          if i < 128 then
            labelsBlock7[(i - 112)]?
          else
            labelsBlock8[(i - 128)]?
  else
    if i < 208 then
      if i < 176 then
        if i < 160 then
          labelsBlock9[(i - 144)]?
        else
          labelsBlock10[(i - 160)]?
      else
        if i < 192 then
          labelsBlock11[(i - 176)]?
        else
          labelsBlock12[(i - 192)]?
    else
      if i < 240 then
        if i < 224 then
          labelsBlock13[(i - 208)]?
        else
          labelsBlock14[(i - 224)]?
      else
        if i < 256 then
          labelsBlock15[(i - 240)]?
        else
          if i < 272 then
            labelsBlock16[(i - 256)]?
          else
            labelsBlock17[(i - 272)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 9)) % 512)).getD 0
def viewsBlock0 : Array View := #[
  ⟨0x66666666,⟨1,by decide⟩,0x62406000,[0x44444444, 0x60606060, 0x66006600, 0x66660000],4,hints 0x140db8dd6d36dbcde7e40db8dd6d36dbcde⟩,
  ⟨0x5a5a5a5a,⟨1,by decide⟩,0x5a485808,[0x48484848, 0x50505050, 0x5a005a00, 0x5a5a0000],4,hints 0x2990d66467190d6647e190d66467190d664⟩,
  ⟨0x33cc33cc,⟨2,by decide⟩,0x32c83088,[0x22882288, 0x30c030c0, 0x33003300, 0x33cc0000],4,hints 0x4191a264381917a647e191a264381917a64⟩,
  ⟨0xff00ff0,⟨4,by decide⟩,0xac00880,[0xaa00aa0, 0xcc00cc0, 0xf000f00, 0xff00000],4,hints 0x5aed74bb88aed74bb7e2ed74bb7f2ed74bb⟩,
  ⟨0xaa55aa55,⟨0,by decide⟩,0xaa40a800,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],5,hints 0x25b1db8c7623218cc87e31db8c7623218cc8⟩,
  ⟨0xc3c3c3c3,⟨0,by decide⟩,0xc2c0c080,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],5,hints 0x4b2ed70bb722ed70bb7e2ed70bb722ed70bb⟩,
  ⟨0xffffffff,⟨0,by decide⟩,0xfac8f888,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],6,hints 0x5b990c46468990c46467190c46468990c4647e190c46468990c46467190c46468990c464⟩
]
def viewsGet (i : Nat) : Option View :=
  viewsBlock0[(i - 0)]?
def nodesBlock0 : Array Node := #[
  ⟨0,3,[0x44440000, 0x60606060, 0x66006600, 0x66660000],hints 0x1b71276b6dbb0180b75bcde6ec05f90381b6e1edb80b7606dd⟩,
  ⟨0,3,[0x22220000, 0x60606060, 0x66006600, 0x66660000],hints 0x1b6fc8736dbb0280b75bcde6ec06190381b6e1cdb89b7606dd⟩,
  ⟨0,4,[0x44444444, 0x60606060, 0x66006600, 0x66660000],hints 0x6d42db50e7e3f21d0b71b69f8da6e3f1b90185c0602fc80b7216dc80b69bcdc87379b8da6e4061d0100bf1f90385c0e06fc81802170c81b91c9136d36a26e46dc0db4db89b9dcf036e37206e76ec4db8dd⟩,
  ⟨1,3,[0x48484848, 0x5a005a00, 0x5a5a0000, 0x5a5a5050],hints 0x2166b699ad8c6b673d9aace32348ce64323e1f06432320e064⟩,
  ⟨1,3,[0x5050, 0x48484848, 0x5a005a00, 0x5a5a0000],hints 0x19d1288338c8f93d190c8c838191ec6b35b4d8c6b69190ce64⟩,
  ⟨1,4,[0x48484848, 0x50505050, 0x5a005a00, 0x5a5a0000],hints 0x6742d9d0e7e3f21d0b6bb39f8ce35bf0d60485c2c06fc7b1ae166b35b38d6d28734da4ce631ae1c6b323f0c8f885be5f0fc3d192166432390c8c7673218ee4381919c64321acc9026934a046b33991a464⟩,
  ⟨2,3,[0x22882288, 0x30c030c0, 0x33cc0000, 0x33cc3300],hints 0x1f8706a1c17abd68bddacd132340dc64323e5f264322ecd664⟩,
  ⟨2,3,[0x3300, 0x22882288, 0x30c030c0, 0x33cc0000],hints 0x1a30380b44c8f93e190c8bb35991ee70383517abd68190dc64⟩,
  ⟨2,4,[0x22882288, 0x30c030c0, 0x33003300, 0x33cc0000],hints 0x3842ce0077e3f00d0b7b9c1f87068bf1a30185c0e02fc80b4616d180b41a8d1381c1a2d05ec04e0bd3242cc8f97e3e5f30b3e191f864321c0c91268342247037191a06432370c8bb68aed76dc35991a264⟩,
  ⟨3,3,[0xaa00aa0, 0xcc00cc0, 0xf000000, 0xff00000],hints 0x216fe5d40998ba5d44608ba5dbfa24bb5dc4a24bb5d2ed7703⟩,
  ⟨3,3,[0xf00000, 0xaa00aa0, 0xcc00cc0, 0xff00000],hints 0x17502812e97712892ed74bb5dc0dfcfe812ea04ba84aee22bb⟩,
  ⟨3,4,[0xaa00aa0, 0xcc00cc0, 0xf000f00, 0xff00000],hints 0x542e17117e3f2230b7f025f8fe5d3f1750285c0a04fc612ea16ba5d41574c788b1d8f055eaea22ba5dc2d77127e3f2250b892edf8bb5dc4576c882b2191115f2ee0abb892e974bb812ed76ba5dc4a0503⟩,
  ⟨4,3,[0x80408040, 0xa854a854, 0xaa00aa00, 0xaa550000],hints 0x18afc70b158f0b7e31d90c863c41f9028142ddcc563319dec7⟩,
  ⟨4,4,[0x80408040, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb6237216fc6e37988dc6231e16fc63b2190c76cb1db80c7e42df90b77311dcc480b7204c7⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xa854a854, 0xaa00aa00, 0xaa550000],hints 0x311f8cb623f216fc85b121ac486bf2030185b6588c663371b8fc8140a16c46cb11b6c763c06040c⟩,
  ⟨4,3,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550804],hints 0x6cb1188d96e40602dc6f311b8c463b1e050b6236588db77b7204dc⟩
]
def nodesBlock1 : Array Node := #[
  ⟨4,3,[0x88448844, 0xa050a050, 0xa2510000, 0xaa00aa00],hints 0x7e311c4c46f3118cc66e405f8dc643218edb63c0a04c763b7204c7⟩,
  ⟨4,4,[0x8040804, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb6237216fc6e37988dc623f2050285b11b2c46dbbe04dc083f01efc6236588d980b718ec7⟩,
  ⟨4,3,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa552010],hints 0x62365b2c46e372030b6cb118cc663c0a04c7643218ed963bbe04c7⟩,
  ⟨4,3,[0x88448844, 0x8a450000, 0xa050a050, 0xaa00aa00],hints 0x6f3118cc67e31196c480b7202dc643218edb63b7202c763c09f8c7⟩,
  ⟨4,4,[0x20102010, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb623f2030185b6588c66331e16fc63b2190c76cbbe02c709bf024fc6cb11b2c46e37204c7⟩,
  ⟨4,3,[0x88448844, 0xa850a850, 0xaa00aa00, 0xaa550000],hints 0x633f1c4c66e40602dc633118d017e40a050b633158cdb63b1e04dc⟩,
  ⟨4,3,[0x20502050, 0x88448844, 0xaa00aa00, 0xaa550000],hints 0x623f1e6c463c0a04c7643218edb6e40602dc6f3118cc66e31e04c7⟩,
  ⟨4,3,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa558800],hints 0x6231196d96e40602dc6f379b8cb63b1e050b64b65b6db80b7204dc⟩,
  ⟨4,3,[0x22550000, 0x88448844, 0xa050a050, 0xaa00aa00],hints 0x6f3118cc6643218edb63b7204c77e31196c480b7202dc8131e04c7⟩,
  ⟨4,4,[0x88008800, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x365f8e26cb7203016e379bcdc80bf2050285c09b2db80b7204dc0c3f02efc623102cdc0ab718ec7⟩,
  ⟨4,3,[0x88448844, 0xa040a040, 0xaa00aa00, 0xaa550000],hints 0x623f196c46e40602dc6f3118cc663c2df8c7643218edb63b7202c7⟩,
  ⟨4,3,[0xa040a04, 0x88448844, 0xaa00aa00, 0xaa550000],hints 0x623f1bec463c0e04c76231d8ede6e40602dc6331988de63c098edc⟩,
  ⟨4,3,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa440000],hints 0x623f196c46e40602dc6f3118cc663c09f8c7643218edb63b7202c7⟩,
  ⟨4,3,[0xaa44, 0x88448844, 0xa050a050, 0xaa00aa00],hints 0x773118cc66231d8edb63b7204c76236588fc6e405b90163c098f02⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa44aa44, 0xaa550000],hints 0x3f03afc0e311f8cb6236588dc80c05b81b6e37034ee623198cc785bf18f0263b118edb63b7202c7⟩,
  ⟨4,4,[0x440044, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x365f8e26cb7203016e379bcdc80b1e16fc63b218ed963b7202c77e42df90b6231202dc80b7204c7⟩
]
def nodesBlock2 : Array Node := #[
  ⟨4,4,[0x22002200, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb6237203016e3b988c6633f2050285b21890280b7204dc85bf216fc6cb11b9016e4058ec7⟩,
  ⟨4,3,[0x88440000, 0xa050a050, 0xaa00aa00, 0xaa558844],hints 0x190c863b6db8c780b1dbcc463319f6c78131196c480b7204dc⟩,
  ⟨4,4,[0x88440000, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x31224e26237203016e37988c66331e1621643218edb63b7202c77e3f228c48a31202dc80b7204c7⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000, 0xaa558844],hints 0x42df8d962311b2c47e32d88dc80c05b8dc80c05b8de623198cc763bf204216236588d980b7204dc⟩,
  ⟨4,3,[0x88448844, 0xa050a854, 0xaa00aa00, 0xaa550000],hints 0x633f1c4c66e40602dc633798d017e40a050b633158cdb63b1e04dc⟩,
  ⟨4,3,[0x88448844, 0xa0502010, 0xaa00aa00, 0xaa550000],hints 0x63449e6c66e40602dc6f319b8c663c0a04c7643218ed963b7204c7⟩,
  ⟨4,4,[0x8844, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x31224e26237203016e37988c6633ee050b6236588d980b7204dc7e3f188d9623644adc123718ec7⟩,
  ⟨4,3,[0x88448844, 0xa251a050, 0xaa00aa00, 0xaa550000],hints 0x623f1bec46e40602dc6f3118cc663c0a04c7643218edb63b7204c7⟩,
  ⟨4,3,[0x8040a050, 0x88448844, 0xaa00aa00, 0xaa550000],hints 0x623f196c463bedf8c7643218edb6e40602dc6f3118cc66e31e02c7⟩,
  ⟨4,4,[0x22110000, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb6237203016e37988c6633edf8c7643218edb63b7202c785bf21ac486b1050dc13b7204c7⟩,
  ⟨4,3,[0xa050a050, 0xa844a844, 0xaa00aa00, 0xaa550000],hints 0x623f196c463c0a04c7643218f027e406030b6db118cc66e31e04c7⟩,
  ⟨4,3,[0x8440844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x623f196c46e40602dc6f3118cc663c0a04c7643218edb63b7204c7⟩,
  ⟨4,3,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa55a000],hints 0x6236596c46e372030b6fb118cc663c0a04c7643218ee263c0a04c7⟩,
  ⟨4,3,[0xa550000, 0x88448844, 0xa050a050, 0xaa00aa00],hints 0x6f3118cc6643218edb63b7204c77e31196c480b7202dc8131e04c7⟩,
  ⟨4,4,[0x88448844, 0xa000a000, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb623f2030185c0588c616bf058fc6cb11b8dc63c0a04c7643218f0263c0a04c7638ac54c7⟩,
  ⟨4,3,[0x88408840, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x6cbf1c4d96e42df8dc6f3798cc663c0a04c7643218edb63b7204c7⟩
]
def nodesBlock3 : Array Node := #[
  ⟨4,3,[0x22102210, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x643f192c86e40e02dc6cb218cc863c0a04c76db218ec863c09b8c7⟩,
  ⟨4,3,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa500000],hints 0x623f1c4c46e405f8dc6f3118cc663c0a04c7643218edb63b7204c7⟩,
  ⟨4,3,[0xaa50, 0x88448844, 0xa050a050, 0xaa00aa00],hints 0x6cb718cc67731d8edb63b7204c762311b2fc6e405b90163c098f02⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa50aa50, 0xaa550000],hints 0x3f064fc18b65f8e26cb1188dc85bf1b9016e365b8c663c0a04c71831d8e2f7731d8edb63b7204c7⟩,
  ⟨4,4,[0x500050, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8cb6237216fc6e379b8c463c0a04c7643218f0263b7204c77e42df90b6cb1202dc8131e04c7⟩,
  ⟨4,4,[0xa000a00, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x365f8e26cbf2030185b79b30163c0a04c77731d8edb63c0a04c785bf216fc62311b8dc63c098f02⟩,
  ⟨4,3,[0x88448844, 0xa0500000, 0xaa00aa00, 0xaa55a050],hints 0x188de63319f4dc80b11c4c463b7204c7643218edb63c0a04c7⟩,
  ⟨4,4,[0x88448844, 0xa0500000, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x31224cb6237216366f3118cc67e3f22ec48bb1202dc63c0a04c7643218edb63b7204c763c0a04c7⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000, 0xaa55a050],hints 0x42df8c46cb6588c47e38988dc6e3f202366cb11b2c463c0a04c763c0a04c7643218edb63c0a04c7⟩,
  ⟨4,3,[0x8844a854, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x623f196c47e406030b6db118cc663c0a04c7643218f0263b7204c7⟩,
  ⟨4,3,[0x88440804, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x6244996c46e40602dc6f311b8c463c0a04c7643218edb63b7204c7⟩,
  ⟨4,4,[0xa050, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x31224cb623ea030b6cb11b2c463c0a04c7643218edb63c0a04c77e3f1b2c46cb11b8dc1d31c72c7⟩,
  ⟨4,3,[0x8a458844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x623f192c46e40602dc6f3118cc663c0a04c7643218edb63b7204c7⟩,
  ⟨4,3,[0x80408844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x623f1c4c46e3e9f8dc6f3118cc663c0a04c7643218edb63b7204c7⟩,
  ⟨4,4,[0xa050000, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x311f8e2623e9f8dc6f3118cc663c0a04c7643218edb63b7204c785bf21ac486b1202dc1eb1c78c7⟩,
  ⟨4,3,[0xa050a050, 0xaa00aa00, 0xaa448844, 0xaa550000],hints 0x63c0a04c7623f196c4643218edb6e40602dc6e31e04c76f3118cc6⟩
]
def nodesBlock4 : Array Node := #[
  ⟨4,3,[0x448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x623f196c46e40602dc6f3118cc663c0a04c7643218edb63b7204c7⟩,
  ⟨4,3,[0x88448844, 0xaa00aa00, 0xaa50a050, 0xaa550000],hints 0x6e40602dc623f196c4623798cc663c0a04c763b7204c7643218edb⟩,
  ⟨4,3,[0x50a050, 0x88448844, 0xaa00aa00, 0xaa550000],hints 0x623f196c463c0a04c7643218edb6e40602dc6f3118cc66e31e04c7⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xaa000000, 0xaa00aa00, 0xaa550000],hints 0x311f8cb85bf21ac46e40602dc6f3118cc66e10882dc63c0a04c7643218edb639007ec763b7204c7⟩,
  ⟨4,3,[0x88448800, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x6dc4996db6e40602dc6f379b90163c0a04c7643218edb63b7204c7⟩,
  ⟨4,3,[0x22112200, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x643f196c86e40e02dc78b218cc863c0a04c76db218ec863c09b8c7⟩,
  ⟨4,3,[0x88448844, 0xa050a000, 0xaa00aa00, 0xaa550000],hints 0x6344996c66e40602dc6f319b8c663c0a04c7643218f0263b7204c7⟩,
  ⟨4,3,[0xa050a00, 0x88448844, 0xaa00aa00, 0xaa550000],hints 0x6f3f196de63c0e04c778b1d8ede6e40602dc63319b8de63c098edc⟩,
  ⟨4,4,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000, 0xaa55aa00],hints 0x3f1f8c46242e1acb23b71b8466e40602dc80b71b90122b1d8e4463c0a04c78131d8f0263b7204c7⟩,
  ⟨4,4,[0xaa00, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x44a1afc6e40602dc80b71b90163c0a04c78131d8f0263b7204c785bf188c46e405b90163c098f02⟩,
  ⟨4,4,[0x550000, 0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x44a16c46e40602dc6f3118cc663c0a04c7643218edb63b7204c77e3f21ac480b7202dc8131e04c7⟩,
  ⟨4,5,[0x88448844, 0xa050a050, 0xaa00aa00, 0xaa550000],hints 0x2531216c424c35f8fc2443616cb21b11f8c41f371f8dc1dc0617011c405f9011bb7216dc1ac05b2de1a37188c419b71b2c61740588c614b1df8c71340a170211c09f9021131e16c71040988c80fb1db2c80f31d88c70cc09b2db0a31e02c708c09b8dc0740a030206b1db8c7⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc380c380, 0xc3c30000],hints 0x723f21ce45ec0dfebd5c2e17aff85bf224fc5daee24e45e2f17ae6⟩,
  ⟨5,3,[0x43004300, 0x82828282, 0xc0c0c0c0, 0xc3c30000],hints 0x5c40de4b85dbf224bb5d2ed76e6723f21ce4742e17ab8722ee24bb⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c38080],hints 0x723f21ce45c2e180e5743a1cac05daee24fc8739224e45fb95cce6⟩,
  ⟨5,3,[0x43430000, 0x82828282, 0xc0c0c0c0, 0xc300c300],hints 0x5c3a17ab85db9224bb5d2ed76e67e3921ce481ae180b87e2ee24bb⟩
]
def nodesBlock5 : Array Node := #[
  ⟨5,4,[0x80808080, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90e7239606ff72ba1d0e57fc2df9127e439c91272449cae627bf09cfc26b9098e45c2e176bb⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc200c200, 0xc3c30000],hints 0x723f21ce45c40d80b85c3a17ab85dbf216bb5db921cbb5d2ed76e6⟩,
  ⟨5,3,[0xc200c2, 0x82828282, 0xc0c0c0c0, 0xc3c30000],hints 0x5c41dd2b85dbf224bb5c2ed76e872439f8e45c2f570e85dc4976e4⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc2c20000, 0xc300c300],hints 0x7e3921ce45c3a17ab85c40d80b85db921cbb5dbf216bb5d2ed76e6⟩,
  ⟨5,3,[0xc2c2, 0x82828282, 0xc0c0c0c0, 0xc300c300],hints 0x5c3bd7ab85db9224bb5c2ed76e672439c8fc5c39571035dc4976fc⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc2c2c2c2, 0xc300c300, 0xc3c30000],hints 0x391f90e723f0a8fc29b90a4e428ae20ec05c2e1debd5c39570bb7e42d76bb7243977125dae176e6⟩,
  ⟨5,4,[0x2020202, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90e7239606ff72ba1d0e57faedf90b5daedc90e5dae976e585bf216fc873921ce45c2e224bb⟩,
  ⟨5,4,[0x40404040, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90e722e20ec05c2e1debd5c42df9127e439c912722e971127e42df90b72439c90e72ae176bb⟩,
  ⟨5,3,[0x82008200, 0xc0c0c0c0, 0xc382c382, 0xc3c30000],hints 0x176fc85aed7103752e176ba5dc0216fc893f1dcbb77ae17ab8⟩,
  ⟨5,4,[0x82008200, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90b722e206c05c2e1d0e55c2edf90b5daedc8585d2ed76e585bf216fc87391deb877ae224bb⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc382c382, 0xc3c30000],hints 0x42df90b7e42df90e7e391c8b881b0170ff5c2e1feb872af5710b7e449f8bb5dc3a24585c39570e6⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30082],hints 0x723f21ce472ae170e55c3a1cab85daee24fc7739224e45c39570e6⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3410000],hints 0x723f216e45c40dfeb85c3a17ab85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,4,[0x820082, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90b722e206c05c2e1d0e55c42df9127e3ba24e45c39570e62e3f0b6fc8739170e55c39576bb⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c34100],hints 0x723921cfc5c395cab85c3957ab85dbf224bb5dbba24bb5d2ed76e5⟩,
  ⟨5,3,[0x82828282, 0x82c30000, 0xc0c0c0c0, 0xc300c300],hints 0x5c3a17ab87e3921ce481ae180b85db921cbb5d2ed76e65dbf216bb⟩
]
def nodesBlock6 : Array Node := #[
  ⟨5,4,[0x41004100, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x42df90e7e2e206c05c2e1cabd5c2edf90b5dbba1cbb5d2ed76e52fbf0bcfc72391cab872ae224bb⟩,
  ⟨5,3,[0x82820000, 0xc0c0c0c0, 0xc300c300, 0xc3c38282],hints 0x1c8bb872ed76ba5db9970e85eae20cbb8739224e483ae180b8⟩,
  ⟨5,4,[0x82820000, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90e722e206ff5c2e1d0bd5c2edf8635db921cbb5d2ed76e685bf21ce4873920eb883ae224bb⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000, 0xc3c38282],hints 0x3f1f8e487439c8e487439c8e55c2e1cab87fb0170b8742f570bb5dc2e24638739224e45c39570e5⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c382, 0xc3c30000],hints 0x723f21ce45c40dfeb8742e170ff833f224fc5daee24e45c2f170e6⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc3004100, 0xc3c30000],hints 0x723f21ce45c40de4b85c3a1cab85dbf224bb5db9224bb5d2ed76e5⟩,
  ⟨5,4,[0x8282, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90e722e206ff5c2e1d0bd5c41a24fc8739224e45c39570e585bf0d4e43439170e55c39576bb⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc341c300, 0xc3c30000],hints 0x723f21ce45c3fdd2b85c3a17ab85dc1a24bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0x8200c300, 0x82828282, 0xc0c0c0c0, 0xc3c30000],hints 0x5c40d80b85dbf216bb5d2ed76e6723f21ce4742e17ab8722ee1cbb⟩,
  ⟨5,4,[0x41410000, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x3921d0e722e1fec05c2e1d0bd5c41a16bb5db921cbb5d2ed76e67e3f0dee436b91feb87fae224bb⟩,
  ⟨5,3,[0xc0c0c0c0, 0xc282c282, 0xc300c300, 0xc3c30000],hints 0x85bf21cfc5dbf224bb5db9224bb5c40d80b85c3997ab85dae97700⟩,
  ⟨5,3,[0x2820282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f21ce45c40d80b85c3a17ab85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c3c000],hints 0x723921cfc5c39580b85c3a57ab85dbf224bb5dc4a24bb5d2ed7700⟩,
  ⟨5,3,[0x3c30000, 0x82828282, 0xc0c0c0c0, 0xc300c300],hints 0x5c3a17ab85db9224bb5d2ed76e67e3921ce481ae180b87e2ee24bb⟩,
  ⟨5,4,[0x82828282, 0xc000c000, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x42df90e7e2e206c05c2e21cbd3b3f0eafc72391cab85dbf224bb5dc4a24bb5d2ed77005d9d0e6bb⟩,
  ⟨5,3,[0x82808280, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f216e472c0e00e5743a17abd5dbf224bb5db9224bb5d2ed76e6⟩
]
def nodesBlock7 : Array Node := #[
  ⟨5,3,[0x41404140, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f21ce45d4217eba5d3957aba5dc49f8bb5dc49c8bb732ed76ba⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c00000],hints 0x723f216e45c40df8b85c3a17ab85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0xc3c0, 0x82828282, 0xc0c0c0c0, 0xc300c300],hints 0x723957abd5db9224bb77aed76e672439c8fc5c2e1cb035dc4976fc⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c0c3c0, 0xc3c30000],hints 0x3f0fafc3db91f90b72439c8e585bf1cab85c391cabd5dbf224bb3caed76785db9224bb77aed76e6⟩,
  ⟨5,4,[0xc000c0, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x42df90e7e39616fc72ba1cb0e5dbf224bb5dc4a24bb77aed76e67e42df90b7239170b85dc497712⟩,
  ⟨5,4,[0x3000300, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90b722e206c05c3a1c8b85dbf224bb5db9224bb5d2ed770085bf216fc87391cab8892ee24bb⟩,
  ⟨5,3,[0xc0c0c0c0, 0xc2c28282, 0xc300c300, 0xc3c30000],hints 0x7243a1ce45dbf224bb5db9224bb5c40180b85c3a17ab85dae976e6⟩,
  ⟨5,3,[0x2028282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f21ce45c40d80b85c3a17ab85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc3c0c300, 0xc3c30000],hints 0x723f21ce45c3f580b85c3a17ab85dc4a24bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0x300c300, 0x82828282, 0xc0c0c0c0, 0xc3c30000],hints 0x5c40d80b85dbf224bb5d2ed76e6723f21ce4742e17ab8722ee24bb⟩,
  ⟨5,4,[0x82828282, 0xc0c00000, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x3921d0e722e216c05c3a17ab87e3f108e441b91feb85dc4a24bb5db9224bb5d2ed76e65da0902bb⟩,
  ⟨5,3,[0x82828080, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f21ce47340d80e6743a1ccff5dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0x41414040, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f21ce45d3fd80ba5d3c178ba5dc49f8bb5dc49c8bb732ed76ba⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc300c000, 0xc3c30000],hints 0x723f21ce45c40d80b85c3a1c8b85dbf224bb5db9224bb5d2ed7700⟩,
  ⟨5,3,[0xc300c0, 0x82828282, 0xc0c0c0c0, 0xc3c30000],hints 0x743fd80e85dbf224bb782ed76e872439f8e45c2e1c8e85dc4976e4⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000, 0xc3c3c0c0],hints 0x42df8897239110e47e439c8b85c3f1fec072439c8ff43aed76865dbf224bb5db9224bb83aed7700⟩
]
def nodesBlock8 : Array Node := #[
  ⟨5,4,[0xc0c0, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x3921d0e7240dff0b72439c8ff5dc4a24bb5db9224bb83aed77007e3f1c90e7243970b85dc497712⟩,
  ⟨5,4,[0x3030000, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x391f90e7240df8b85c3a17ab85dbf224bb5db9224bb5d2ed76e685bf21ce487391feb8892ee24bb⟩,
  ⟨5,3,[0x82828282, 0xc0c0c0c0, 0xc3000000, 0xc3c3c300],hints 0x214e45c3a17ab85c43a08b85db9224bb5dc4a24bb5d2ed76e6⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc3000000, 0xc300c300, 0xc3c30000],hints 0x391f88d85bf21ce45c40d80b85c3a17ab85c46230b85dbf224bb5db9224bb5dc4a24bb5d2ed76e6⟩,
  ⟨5,4,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000, 0xc3c3c300],hints 0x3f1f8e47242e1c8d5c395cab85c3fdfeb85c395cab85dc4a24bb5dc4a24bb5dc4a24bb5d2ed76e6⟩,
  ⟨5,3,[0x8282c382, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x85bf21cfc5c40d80b85c39978b85dbf224bb5db9224bb5d2ed7700⟩,
  ⟨5,3,[0x82820082, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f21ce45c40d80b85c3a1ccb85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,4,[0xc300, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x42a1cfc5c40d80b85c395cab85dbf224bb5dc4a24bb5d2ed76e685bf1c8e472ae1cab848aed20bb⟩,
  ⟨5,3,[0x82c38282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x7243a1ce45c4017eb85c3a17ab85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,3,[0x82008282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x723f216e45c40e00b85c3a17ab85dbf224bb5db9224bb5d2ed76e6⟩,
  ⟨5,4,[0xc30000, 0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x42a16e45c3fdfeb85c3a17ab85dc4a24bb5db9224bb5d2ed76e67e3f21ce47fae1feb84a2ed26bb⟩,
  ⟨5,5,[0x82828282, 0xc0c0c0c0, 0xc300c300, 0xc3c30000],hints 0x4ab9216e449439f8fc47c3a170e47391f8e4462e1f8b845bfe1703453fdf8c042ae216b8402e1c8b83fb961ce83f395c8bd3bae21cb838aee16bb36449f8fc3344a171232aedf8bb30aee1cbb2ec49c8e42d44a1d122caedc8bb2bc4970ba2b2edcabb2aaed70bb28449cae6⟩,
  ⟨6,5,[0x22222222, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d767346030168b39a2d180bf2050285b919cd06839da2d369991f27c32191907232191766b32180c90285bf216fc6d339b4ce6e345b8d13118a2464⟩,
  ⟨6,5,[0x44444444, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d767346030168b39a2d180989f07a311898e703118974693142df9127e3699ccf67b71a2d269180c5127e42df90b72339c8ce73b45ced181188c864⟩,
  ⟨6,5,[0xa0a0a0a, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d767346030168b39a2d180989f07a311898e703118974ba312edf90b5daed9ccf5dae576d1312ecc50385bf216fc8733a1cce6e344c4ba312e8c864⟩,
  ⟨6,5,[0x50505050, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d76737216fc6e339b8ce88989f07a311898e7031189746931191f27c321919072322e5b86431190c9027e42df90b673699cda68b460462811897664⟩
]
def nodesBlock9 : Array Node := #[
  ⟨6,4,[0xaaaaaaaa, 0xcccccccc, 0xfafaf0f0, 0xff00ff00, 0xffff0000],hints 0x673f1c0ce68c0602d167345a301313e180623131ce062312e8d262323d8f86432320e464322ecd66431190c903⟩,
  ⟨6,5,[0xaaaa0000, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d767346030168b39a2d180989f0f8311898e7031189746931191f87c32320e464322ecd66431190c90285bf21cce8733a34d14db45f0627c189f264⟩,
  ⟨6,4,[0xaaaaaaaa, 0xcccc8888, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x68439d8d069c0602d36834da701313e0f4623131ce062312e8d262863e4f87c6db419ed06eb4da4d332190c503⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000, 0xffffaaaa],hints 0x3f1f8ce6d3699cce8738d9cd16e371a2d180c05a2ce68b460319311893a627c1e8c462639c0c4625d1a4c4643242df27c6d339b4ce6e345b8d1313e4c503⟩,
  ⟨6,5,[0xaaaa, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d767346030168b39a2d180989f0f8311898e70311897469313d5f2fc6d339b4ce6e345b8d1313e4c50385bf1b4ce6d339b8d16e344c4f8313e0c864⟩,
  ⟨6,5,[0x55550000, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x33a1ce367346030168b39a2d180989f07a311898e70311897469313d6166432320e464322ecd66431190c9027e3f22ace8ab3a02d180b46046281189f264⟩,
  ⟨6,5,[0xcc00cc, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d767346030168b39a2d180b1e16fc63b0d8ece63b45a6c7323e4f864323219064322ecd66463990c9127e42df90b7233a02d180b44c46232320c8c8⟩,
  ⟨6,5,[0x33003300, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x391f90b72346030168b91a2d180989f07a3130dc862312e8d262323e4f86432320e464322ecd66431190c90385bf216fc67339a2e768b9d8e62891922464⟩,
  ⟨6,4,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xffccff00, 0xffff0000],hints 0x673f1aece68c05d6d167345a311313dcf4623131ce062312e8d262323e5966432320e464322ecd66431190c912⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccc0000, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x33a1cd767346030168b39a2d18098a167a3131ce062312e8d2627e3f236ce51b3a02d180b45f062323e5f26432320e464322ecd66431190c912323e5f264⟩,
  ⟨6,4,[0xaaaa8888, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x67bf1c4cf6940602d267b49a5017e3e0f47a7233da0d073b49a6d3323e4f86432320e464322ecd66431190c903⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000, 0xffffcccc],hints 0x42df8ce723919cce7e4399cd173b9da2d180c05a2ce68b460262313f1f07a72339c8ce73b45ced18c990c8a5323e4f86432320e464322ecd6647c190c903⟩,
  ⟨6,5,[0xcccc, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x33a1cd767346030168b39a2d180bd1f10b72339c8ce73b45ced1323e5f26432320e464322ecd6647c190c9037e3f1c8ce72339ced173b44c462323e4c8f9⟩,
  ⟨6,5,[0x33330000, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f90e67346030168b39a2d180bd1f8623131ce062312e8d262323e4f86432320e464322ecd66431190c91285bf21cce8733a2cd18b345f062891922464⟩,
  ⟨6,5,[0xf000f0, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x42df90e7e34616fc68b35a30e313e0f4623131ce062312e97462323e4f86432320e464322ed766431190c9037e42df90b6733a02d15d18974625d9917664⟩,
  ⟨6,5,[0xf000f00, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d7673f2030185b359d01313e0f4623131d8e62312e8d262323e4f864323219064322ecd66431190c90385bf216fc87339a2d1639898e62641919064⟩
]
def nodesBlock10 : Array Node := #[
  ⟨6,4,[0xcccccccc, 0xf0f0f0f0, 0xfafaaaaa, 0xff00ff00, 0xffff0000],hints 0x67439c4ce323e4f86432320e46468c2db0d167345a3115d990d664313e0f4623131ce06232188c912312e8d262⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccccccc, 0xf0f00000, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x33a1d0e6734616d867345a30e7e3f22ace8ab3a02d1313e0f4623131ce062312e8d2623140a0462323e4f86432320e464322ecd66432469566431190c903⟩,
  ⟨6,4,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00f000, 0xffff0000],hints 0x673f1aece7f40602d868b459d01313e1946231339a062312e8d262323e59664323399e64322ecd66431190c903⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000, 0xfffff0f0],hints 0x42df91c673395ace7e35d9cd168bf202d8674399d01312e97462313e1f0623131ce062312e97462322ed7664323e5f26432320e464322ed766431190c903⟩,
  ⟨6,5,[0xf0f0, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x33a1d0e673ea030b674399d01313e0f4623131ce062312e97462323e4f86432320e464322ed766431190c9037e3f19d0e67439a2d15d18974625d9917664⟩,
  ⟨6,5,[0xf0f0000, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x339f8d7673e9f8d167345a30e313e1f0623131ce062312e8d262323e5f26432320e464322ecd66431190c90385bf21cce8733a02d17c189f0627c991f264⟩,
  ⟨6,4,[0xaaaaaaaa, 0xf0f0f0f0, 0xff00ff00, 0xffcccccc, 0xffff0000],hints 0x313e0f462673f1aece63988e06268c0602d15d188d26267345a301323e4f86431190c90332320e464322ecd664⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff000000, 0xff00ff00, 0xffff0000],hints 0x339f8d785bf21cce68c0602d167345a30168c5a2cd1313e0f4623131ce0623146d6262312e8d262323e4f86432320e4643244a2464322ecd66431190c903⟩,
  ⟨6,4,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f000, 0xff00ff00, 0xffff0000],hints 0x85c39aed768c0602d167345a301313e180623131d7a6231345a662323e58264323217c6432345a46431190c903⟩,
  ⟨6,5,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000, 0xffffff00],hints 0x3f1f8ce6742e1cd78e345a2b368c0602d180b45a3013131d8e62313e1f0623131d8e62312e8d262323219064323e5f264323219064322ecd66431190c903⟩,
  ⟨6,5,[0xff00, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x42a1cfc68c0602d180b45a301313e0f4623131d8e62312e8d262323e4f864323219064322ecd66431190c90385bf19cce68c05a301639898e62641919064⟩,
  ⟨6,5,[0xff0000, 0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x42a16ce68c0602d167345a301313e1f0623131ce062312e8d262323e5f26432320e464322ecd66431190c9037e3f21cce80b4602d17c189f0627c991f264⟩,
  ⟨6,6,[0xaaaaaaaa, 0xcccccccc, 0xf0f0f0f0, 0xff00ff00, 0xffff0000],hints 0x5b33a16ce5ac39f8fc5a43a16d759339f8ce58345f8d157c06170157405f9015634616d1554059cce54b461cd18e3459cd18e4061d0154189f86253be216f8533e1f87a5218a166251189c86250b1d9cc78db1dc8708d9899c628f189ce628f2e9a2ba8f2e9ce698f189a2625019216644fbe5f8f94f3e6167c4e191f8648e991b4648eb219cc88eb21b4728e9919c644d191b8644caeda2bb8d2edb86b8d191a2644c448c4624b99204648c990c4648cc4a0503⟩
]
def nodesGet (i : Nat) : Option Node :=
  if i < 80 then
    if i < 32 then
      if i < 16 then
        nodesBlock0[(i - 0)]?
      else
        nodesBlock1[(i - 16)]?
    else
      if i < 48 then
        nodesBlock2[(i - 32)]?
      else
        if i < 64 then
          nodesBlock3[(i - 48)]?
        else
          nodesBlock4[(i - 64)]?
  else
    if i < 128 then
      if i < 96 then
        nodesBlock5[(i - 80)]?
      else
        if i < 112 then
          nodesBlock6[(i - 96)]?
        else
          nodesBlock7[(i - 112)]?
    else
      if i < 144 then
        nodesBlock8[(i - 128)]?
      else
        if i < 160 then
          nodesBlock9[(i - 144)]?
        else
          nodesBlock10[(i - 160)]?
def fastViews : Fast.Table View := ⟨7,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨173,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 7 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_0 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_64 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_80 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_96 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_112 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 128 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_144 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 144 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkNodes_160 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 160 13 = true := by decide +kernel
theorem mergeNodes_1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 checkNodes_0 checkNodes_16
theorem mergeNodes_2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mergeNodes_1 checkNodes_32
theorem mergeNodes_3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mergeNodes_2 checkNodes_48
theorem mergeNodes_4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mergeNodes_3 checkNodes_64
theorem mergeNodes_5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mergeNodes_4 checkNodes_80
theorem mergeNodes_6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mergeNodes_5 checkNodes_96
theorem mergeNodes_7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 16 mergeNodes_6 checkNodes_112
theorem mergeNodes_8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 144 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 128 16 mergeNodes_7 checkNodes_128
theorem mergeNodes_9 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 160 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 144 16 mergeNodes_8 checkNodes_144
theorem mergeNodes_10 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 173 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 160 13 mergeNodes_9 checkNodes_160
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 173 = true := mergeNodes_10
def rootViewIdx : Nat := 6

end SignedProjection

abbrev W32 := BitVec 32

def pt32 (m : ℕ) : X := fun i : Fin 7 =>
  match i.val with
  | 0 => m.testBit 0
  | 1 => m.testBit 1
  | 2 => m.testBit 2
  | 3 => false
  | 4 => true
  | 5 => m.testBit 3
  | _ => m.testBit 4

def proj32 (f : F) : W32 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 32 => f (pt32 m.val))).cast
    List.length_ofFn

theorem proj32_getLsbD (f : F) (m : ℕ) :
    (proj32 f).getLsbD m = if m < 32 then f (pt32 m) else false := by
  simp only [proj32, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 32 <;> simp [hm]

def norm32 (w : W32) : W32 := if w[0] then ~~~w else w

theorem norm32_not (w : W32) : norm32 (~~~w) = norm32 w := by
  unfold norm32
  cases hw : w[0] <;> simp [hw]

theorem norm32_const (b : Bool) : norm32 (proj32 (fun _ => b)) = 0 := by
  cases b <;> decide

theorem norm32_zero : norm32 0 = 0 := by decide
theorem norm32_allOnes : norm32 (BitVec.allOnes 32) = 0 := by decide

theorem signedOps32_zero_bit (a b z : W32) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj32_not (f : F) : proj32 (fun x => !f x) = ~~~(proj32 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj32_getLsbD, proj32_getLsbD]
  by_cases hm : m < 32 <;> simp [hm]

theorem proj32_and (a b : F) : proj32 (comb true a b) = proj32 a &&& proj32 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj32_getLsbD, proj32_getLsbD, proj32_getLsbD]
  by_cases hm : m < 32 <;> simp [hm, comb]

theorem proj32_or (a b : F) : proj32 (comb false a b) = proj32 a ||| proj32 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj32_getLsbD, proj32_getLsbD, proj32_getLsbD]
  by_cases hm : m < 32 <;> simp [hm, comb]

def Holds32 (S : Finset W32) (w : W32) : Prop :=
  norm32 w = 0 ∨ norm32 w ∈ S

theorem holds32_comb (S : Finset W32) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds32 S (proj32 a)) (hb : Holds32 S (proj32 b)) :
    Holds32 S (proj32 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds32 (insert z S) (proj32 (comb t a b)) := by
  have h32 : ∀ (x y : W32) (hx : norm32 x = 0 ∨ norm32 x ∈ S) (hy : norm32 y = 0 ∨ norm32 y ∈ S),
      (norm32 (if t then x &&& y else x ||| y) = 0 ∨ norm32 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm32 (if t then x &&& y else x ||| y) = 0 ∨
        norm32 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W32, norm32 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm32 at hu
      cases h : u[0]
      · simp [h] at hu; exact Or.inl hu
      · simp [h] at hu
        have := congrArg (~~~ ·) hu
        simpa using Or.inr this
    rcases hx with hx0 | hxm
    · rcases hz_all x hx0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show (0 : W32) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W32) &&& y = 0 from BitVec.zero_and]; exact norm32_zero
      · left
        cases t
        · left
          change norm32 (BitVec.allOnes 32 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm32_allOnes
        · change norm32 (BitVec.allOnes 32 &&& y) = 0 ∨ norm32 (BitVec.allOnes 32 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W32) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W32) = 0 from BitVec.and_zero]; exact norm32_zero
      · left
        cases t
        · left
          change norm32 (x ||| BitVec.allOnes 32) = 0
          rw [BitVec.or_allOnes]; exact norm32_allOnes
        · change norm32 (x &&& BitVec.allOnes 32) = 0 ∨ norm32 (x &&& BitVec.allOnes 32) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm32 x ∨ x = ~~~(norm32 x) := by
      unfold norm32; cases h : x[0] <;> simp
    have ey : y = norm32 y ∨ y = ~~~(norm32 y) := by
      unfold norm32; cases h : y[0] <;> simp
    generalize hu_eq : norm32 x = u at hxm ex
    generalize hv_eq : norm32 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm32_not, norm32_zero, norm32_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm32, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W32) (hz : z ∈ SignedProjection.signedOps u v) : norm32 z = z := by
        unfold norm32; simp [signedOps32_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W32) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm32 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm32 (if t then x &&& y else x ||| y) = 0 ∨
            norm32 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm32_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm32_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm32_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm32_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj32 (comb t a b) = if t then proj32 a &&& proj32 b else proj32 a ||| proj32 b := by
    cases t
    · exact proj32_or a b
    · exact proj32_and a b
  rw [hc]
  exact h32 (proj32 a) (proj32 b) ha hb

theorem holds32_of_av {s : Set F} {S : Finset W32} (hS : ∀ g ∈ s, Holds32 S (proj32 g))
    {f : F} (hf : Av s f) : Holds32 S (proj32 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm32_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj32_not]; simpa [Holds32, norm32_not] using hS u hu

theorem prog_to_build32 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W32, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds32 S (proj32 g)) →
      norm32 (proj32 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm32 (proj32 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds32_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds32_of_av hS ha
    have hhb := holds32_of_av hS hb
    rcases holds32_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps32_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars32 : List W32 :=
  [0xaaaaaaaa#32, 0xcccccccc#32, 0xf0f0f0f0#32, 0xff00ff00#32, 0xffff0000#32]

def f1 : F := rs 3 false target
def f2 : F := rs 4 true f1

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f2_norm : norm32 (proj32 f2) = 0xfac8f888#32 := by decide +kernel

def rootMatches32 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfac8f888#32 : W32) &&
      SignedProjection.vk v == 6 &&
      (SignedProjection.vs v).toFinset == vars32.toFinset

theorem no_f2_6 : ¬ CoreSigned.build SignedProjection.signedOps (0xfac8f888#32 : W32) 6 vars32.toFinset := by
  have shape : rootMatches32 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches32, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches32, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

theorem low7_f2 : Low 7 f2 := by
  intro k p
  by_contra hlt
  have hk : k ≤ 6 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm32 (proj32 f2)) k vars32.toFinset := by
    apply prog_to_build32 p vars32.toFinset
    · intro u hu
      simp only [vars32, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
    · rw [f2_norm]; decide
  rw [f2_norm] at hb
  exact no_f2_6 (SignedProjection.pad_build hk hb)

theorem nsmp1 : ¬ Smp 3 false target :=
  good_at (i := 3) (c := false) (f := target) 1 0 3 (by decide +kernel)

theorem nsmp2 : ¬ Smp 4 true f1 :=
  good_at (i := 4) (c := true) (f := f1) 36 0 3 (by decide +kernel)

theorem low9_target : Low 9 target :=
  one 3 false nsmp1 (one 4 true nsmp2 low7_f2)

theorem filter_lt_of_exists (gs : List Gate) (h : ∃ g ∈ gs, g.op = .not) :
    (gs.filter fun g => !isNot g).length < gs.length := by
  induction gs with
  | nil => simp at h
  | cons a rest ih =>
    rcases h with ⟨g, hg, hnot⟩
    by_cases ha : a.op = .not
    · have hna : (!isNot a) = false := by simp [isNot, ha]
      simp only [List.filter_cons, hna, Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hne : g ≠ a := fun e => ha (e ▸ hnot)
      have lt := ih ⟨g, (List.mem_cons.mp hg).resolve_left hne, hnot⟩
      have hna : (!isNot a) = true := by
        cases a with | mk op ins => cases op <;> simp_all [isNot]
      simpa [List.filter_cons, hna] using Nat.succ_lt_succ lt


theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 10 ≤ t := by
  intro t ⟨⟨gs, o⟩, hF, hsize, hev⟩
  have hnot := has_not_gate ⟨gs, o⟩ hF hev
  have hlt := filter_lt_of_exists gs hnot
  have hlegal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (hF g hg).1, (hF g hg).2⟩
  obtain ⟨k, hk, p⟩ := toProg gs hlegal o
    (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = target := by
    funext x
    rw [← hev x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h9 := low9_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_94464__k10_aux

theorem PEqualNP.Outside.V_meta_94464__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672531757933644783235625950696134007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (6672531757933644783235625950696134007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_94464__k10_aux.upper, PEqualNP.Outside.V_meta_94464__k10_aux.lower⟩
