import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97057__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (4439481555159894146141314422228385791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [8, 9]⟩,
    ⟨.and, [7, 10]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [12, 13]⟩,
    ⟨.and, [6, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.not, [16]⟩], 17⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 11 :=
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

abbrev Word := BitVec 64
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
abbrev V64 := BitVec 64

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 64) (qq : q < 64)
    (cert : mismatch g ws p q = true) (k : ℕ) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  intro h
  have parts := Bool.and_eq_true_iff.mp cert
  let D : V64 → Prop := fun w => bitAt w p ≠ bitAt w q
  have dg : D g := by simpa [D] using parts.1
  have hop (a b : V64) (z : V64) (hz : z ∈ signedOps a b) (dz : D z) : D a ∨ D b := by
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
abbrev View := Word × Fin 64 × Word × List Word × Nat × (Nat → Nat)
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
  | 0 => mismatch g ws (val % 64) ((val/64)%64)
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
def wb0 : Array (BitVec 64) := #[0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xffff00000000,0xffffffff00000000,0xcc00cc00cc00cc0,0x6600660066006600,0x6060606060606060,0xaa00aa00aa00aa0,0x55000055000000,0x5500aa00000000,0x30300000c0c0000,0x303303000000000,0xff000000ff00000,0x6666000066660000,0x44008844008800,0x30030000c00c000,0xffff000000000000,0xf000f000f000f00,0x4444444444444444,0xaaaaaaaa0000,0xcccccccc0000,0xf0f0f0f000000000,0xff00ff000000,0xff00ff0000000000,0xcccccccc00000000,0xf0f0f0f00000,0xaaaaaaaa00000000,0xf000f0000000000,0x4444444400000000]
def wb1 : Array (BitVec 64) := #[0xf000000f000000,0x4400440022002200,0xc000c00c000c00,0xff00ff000000000,0x4040404020202020,0x505a0a000000000,0x2020202040404040,0x2222222200000000,0x33cc0000000000,0x4444000022220000,0x404808004048080,0x500a0000500a000,0xf000f000000000,0x6666666600000000,0x2222000044440000,0xc000c0000c000c0,0xa000a0000a000a0,0x30c0000030c000,0xf00000000f00000,0x22880000228800,0xa000a00a000a00,0x2200220044004400,0x33000000330000,0x505000005050000,0x202202008088080,0x5000a05000a000,0x55aa000055aa0000,0x3c3c00003c3c0000,0x4488448844884488,0x3c003c003c003c00,0x50a050a050a050a0,0x2828282828282828]
def wb2 : Array (BitVec 64) := #[0x202000008080000,0x50000050000000,0x3c3c3c3c00000000,0x3030303030303030,0x5500550055005500,0x55aa55aa00000000,0x2020202000000000,0xc000c0000000000,0x4400440000000000,0x848484840000,0x8822882200000000,0x1428000014280000,0xa500a50000000000,0xa5a5000000000000,0xa0a0a0a000000000,0xa500a5000000,0xc030c0300000,0xcc00cc0000000000,0xc030c03000000000,0xa5a500000000,0xcc00cc000000,0xcc33000000000000,0xa000a000000000,0xa0a0a0a00000,0x8484848400000000,0x882288220000,0xcc3300000000,0xf0000000f00000,0x2222000022220000,0x4444000044440000,0xf0000000f000000,0xa0a000000000]
def wb3 : Array (BitVec 64) := #[0xcc0000000000,0x1428142800000000,0x55aa00000000,0x1020102010201020,0xcc00cc000000000,0xaa00aa000000000,0x1400140014001400,0x3c3c00000000,0x6600660000000000,0x6060606000000000,0xff000000000,0x202101000000000,0x5000a000000000,0x50000a00000000,0x202202000000000,0x101101000000000,0x101000008080000,0x5000050000000,0x102102000000000,0x5000a00000000,0x102000004080000,0x666600000000,0x30230000c08c000,0x30030000c08c080,0x54008854008800,0x4400885400a800,0x5000a000,0x303000000000,0x8088080,0x300300000000000,0xff0000000000000,0x2200000044000000]
def wb4 : Array (BitVec 64) := #[0xaa000000aa00000,0x8800008800,0x660066000000,0x3c003c0000000000,0x55aa000000000000,0xaa00000000,0x6060000060600000,0xa00000000a00000,0x6600000066000000,0x3c003c000000,0xcc000000cc00000,0x4488448800000000,0x606060600000,0xc000000c000000,0x30000000c000,0xaa00aa00000,0x50a050a000000000,0x20800000208000,0x2222222222222222,0xf000f000f000f0,0xcc00cc00000,0x448844880000,0x4040000020200000,0x282828280000,0x500050000000000,0x50a050a00000,0x6666000000000000,0x44008800000000,0x3c3c000000000000,0x400800004008000,0x2828282800000000,0xc0300000000]
def wb5 : Array (BitVec 64) := #[0x202020200000,0x444444440000,0x550000000000,0xf0f000000000,0x550055000000,0x44440000,0x8822000000000000,0xff0000000000,0xff000000ff000000,0x441100000000,0x3030303000000000,0xcc00cc00cc00cc00,0xcccc0000cccc0000,0x50005000000,0xa0a0a0a0a0a0a0a0,0xa500000000,0xaaaa0000aaaa0000,0x440044000000,0x802080200000,0x840084000000,0xfcfcf0f0fcfcf0f0,0xaaaa00000000,0x303030300000,0xf000f000000,0x8484000000000000,0xc030000000000000,0x8020802000000000,0xc08c000,0xf00000000000000,0x505000000000000,0x8400840000000000,0x54008800]
def wb6 : Array (BitVec 64) := #[0x44000054000000,0x4444000000000000,0xc000c000000,0x33000000000000,0xcccc00000000,0xf0000000000000,0xffaaaaaaffaaaaaa,0xfcfcccccfcfccccc,0x212100000000,0x2222000000000000,0xa500000000000000,0xf0f00000f0f00000,0x30000000c080000,0xf000000,0xffaaff00ffaaff00,0x5500550000000000,0x880000220000,0x22880000000000,0x2020000004040000,0xf0f00000f0f0,0x4020402000000000,0x402040200000,0x442200000000,0x4000400000200020,0x3333000033330000,0x5a0000000000000,0xa0000a000a0,0x100008080000,0x100100004004000,0xff00f000ff00f000,0xaa008800aa00000,0xc8000000c800]
def wb7 : Array (BitVec 64) := #[0x850000000,0x842100000000,0xa000000a000000,0x8421000000000000,0xc0000c0000000000,0xff00cc00ff00000,0xa00000a000000000,0xf0f00000000,0x401080200000,0x210084000000,0x500a00000000000,0x240024000000,0x2400240000000000,0x2222220044444400,0x2000200004000400,0xc00c0000000,0x82008200000,0x800080000200020,0x80008008000800,0xc3000000000,0xc00000000300000,0xc30000000000000,0xc00000000c00000,0x500200005002000,0x2020200040404000,0xcc000000cc0,0x100100008008000,0x4422000000000000,0x22220000,0x440088000000,0x4400000000220000,0x200200008008000]
def wb8 : Array (BitVec 64) := #[0xaaaa8888aaaa8888,0xf000c000000000,0xaa00aa00aa00aa,0x2200220000000000,0x6600600066000000,0xc0c0000,0xc000c00,0x44008800,0x8400008400000000,0x30003000000000,0x4400000011000000,0xc00000300000,0xc0c00000000,0x4000400010001000,0x8020401000000000,0x30c00000000000,0x408040800000000,0xa0800000a080,0x4000400020002000,0x2000200040004000,0x2222220000000000,0xa000a0,0x1400140000000000,0x404040400000000,0x20202020,0x4040404000000000,0xc000000000c0000,0x4444404000000000,0x404008004040080,0x40000840000800,0x220044004400,0xc0000000c000]
def wb9 : Array (BitVec 64) := #[0x500000005000000,0x30400000304000,0x44000044000000,0x555500000000,0x404000004040000,0xfafafafafafafafa,0x504a08000000000,0x8484000000,0xa0a0000000,0xaaaa0000aaaa,0x800080000080008,0xc00c000c00,0xf00000,0xa000a0000000000,0x500000000f00000,0x202080800000,0xf0f00000f0f0000,0x6060600060600000,0x808004040000,0xa000800a000800,0xff00000000,0x3000000f000000,0xaa000000aa0,0x303000003030,0x404808000000000,0x550000005500,0x2020000040400000,0x404020202020,0x2020000010100000,0x660000006600,0x808000008080,0x6666660066660000]
def wb10 : Array (BitVec 64) := #[0xf000a0000f000a0,0x55000000,0xcc008800cc00000,0xff00aa00ff00000,0x2424000000000000,0x44004400,0xc00c000,0x8800440000000000,0x28002800000000,0x606000006060,0x40008040008000,0xc000c000000000,0x820082000000000,0x8400210000000000,0x504a0800504a080,0x30000000300000,0x30000000c000000,0xff000000ff00,0xf000c00f000c00,0x4400400022002000,0x4000840008000,0xffffccccffffcccc,0x2000200010001000,0xff000000ff0000,0x80008000080008,0xa00000000a0000,0x404000022220000,0xffffaaaaffffaaaa,0x6666606066660000,0x3c3c30303c3c3030,0x800080000800080,0xa0000005000000]
def wb11 : Array (BitVec 64) := #[0x1020102000000000,0x80008004000400,0x480048000000000,0x5a000000000,0x2002000000000,0x22000000220000,0x22000044440000,0x8020080200000000,0x80280200000,0x100100000000000,0x100000004000,0xffffff00ffffff00,0x4444404022222020,0xc00080000c00080,0xf000a0000000000,0xa0000000a000,0x5555000055550000,0x22002200000000,0xc0c0c0c0c0c0c0c,0x48004800000,0xa5a5a5a500000000,0x880000008800,0x333300000000,0xcccc8888cccc8888,0x8080202000000000,0xcccc0000cccc,0xcc33cc3300000000,0x242400000000,0x32c8000032c800,0xfffff0f0fffff0f0,0x200100008004000,0x22080000220800]
def wb12 : Array (BitVec 64) := #[0xffccffccffccffcc,0x32c80000000000,0x55aa550055aa5500,0xa00005000000,0xf0f0f000f0f0f000,0x4400000022000000,0x5000800000000,0x6420600000000000,0x8888cccc0000,0x2222000044000000,0xffcc0000ffcc,0xfafa00000000,0xfafa0000fafafafa,0x30000000c080,0x30030000c000000,0x600064200000,0xc00080000800000,0xffffffffffffffff,0x60006060606060,0x400a08000000000,0x202100000000000,0xff00ff00000,0x5a005a000000000,0x1428142814281428,0x2080000020800,0x1428100814280000,0x3c3c3c3c0000,0xa5a5a5a5a5a5a5a5,0x5500aa50000000,0x302300000000000,0xa584a58400000000,0x45000045000000]
def wb13 : Array (BitVec 64) := #[0xfca8f88800000000,0x30000c00c000,0x508854a80000,0xca0088000000000,0x4444444420202020,0xcc33cc330000,0x11000011000000,0x8080000,0x5500aa44008800,0x3003000000000,0x3c283c003c283c00,0x40404040000,0x800008000,0x30330000c00c000,0x3c3c3c3c3c3c3c3c,0x5000a010002000,0x2222222244440000,0x55002255000000,0x4008804008800,0x44008854008800,0x50000000,0xffcc0000ffccffcc,0xffcc00000000,0x50000800000000,0xa5a5a50000000000,0xf000000c00,0x55aa448855aa4488,0x33c0000033c000,0x20880000208800,0x33ff000033ff0000,0x3000000030000,0x22000000440000]
def wb14 : Array (BitVec 64) := #[0x8421842100000000,0x10002000,0xc000c0000300030,0x10002010002000,0x1000a01000a000,0x5000000050000,0x55008800,0x6666444466664444,0x3000300000,0xf000c00,0xc000000c00,0x28002800280028,0xf000c00f000000,0xff000000ff00ff00,0x8000c200000,0xf000000c000000,0xf000f00c000c00,0xf0ff0000f0ff0000,0xff00ff00ff00ff0,0x44008844000000,0xa0008008000000,0x44444400,0xffff2222ffff2222,0x220000004400,0xff00ffffff00ff00,0x30330300c00c000,0x55000000000000,0x20c80000000000,0x5500aa55000000,0x30100000c040000,0x2002000080080,0x10030000400c000]
def wb15 : Array (BitVec 64) := #[0x20c80000200000,0x303000004040000,0xff000000,0x30300300c0c0000,0x30000000c0c0000,0x303000000000000,0x30330300c0c0000,0x4a0008000000000,0xf000000000,0xfcfccccc00000000,0xffffffff0000,0xc030c030c030c030,0x50008000000000,0xa5a5848400000000,0xca008800ca00000,0x30330000c0cc000,0xa400008000000000,0x30030000c0000,0x55aa50a055aa50a0,0x400808004008080,0xf888fca80000,0xc00080000200000,0x30000003000000,0x6000600060006000,0x2424242400000000,0x2222220044440000,0x40008000000000,0x6060000060606060,0xc832c8320000,0xa500a500a500a500,0xa5a50000a5a50000,0x303300000000000]
def wb16 : Array (BitVec 64) := #[0x54a8508854a80000,0xffffaaaa00000000,0x3c2838083c280000,0x101001008080000,0x102100004084000,0x606000000000,0x11002200000000,0x54a8508800000000,0xc000c00c000000,0xcc33cc33cc33cc33,0x55008800000000,0xcc20c800cc200000,0x10400000104000,0x10000200000000,0x100000008000,0x1001000000000,0xffffaaaa0000,0x202001008080000,0x50008050008000,0x2001000000000,0x32000000320000,0x40000800000000,0xcccc8888cccccccc,0x31c0000031c000,0x222200004400,0x55008855008800,0x20c0000020c000,0x5f5f00005f5f0000,0x11000000110000,0xa4a0a080a4a00000,0x6464606064646060,0x501a0000501a000]
def wb17 : Array (BitVec 64) := #[0x8000008000,0x880000a800,0x202200008088000,0x303303008080000,0x44000055000000,0x50002050000000,0x8484848484848484,0x10002000000000,0x202200000000000,0x200000008000,0xcc0000330000,0x200200000000000,0x30003003000000,0x50000850000800,0x500000000500000,0x500a0800500a080,0x505808005058080,0x100200001002000,0xf0000000000,0xf000f0000f00000,0x500050000500000,0xa000a0000a00000,0xf000a0000a000a0,0xf000f0000a000a0,0xff00ffaa0000,0xa00000000a0,0xf000a0,0xffccffcc00000000,0xaa000000aa00aa0,0xaa000000000,0xf000a0000f00000,0x222200000000]
def wb18 : Array (BitVec 64) := #[0x22002200440000,0xcccc000000000000,0xa5a5a0a00000,0xffaaff0000000000,0x84840000,0xcc33c03000000000,0xcc33882200000000,0xc832c83200000000,0x444400000000,0x4040404020200000,0x2222220044004400,0x4444000020200000,0x4444404022220000,0x404000002020,0x404a0800404a080,0x505a0000505a000,0xaa00aa00000000,0x101000001010000,0x400a0000400a000,0x200008080000,0x400088200000,0xf00000000a00000,0xf0f0fcfc0000,0x800c0200000,0xc020080000000000,0x4488000044880000,0x404040402020000,0x102102004084080,0x202002008080000,0x102100000000000,0xf000ff000000,0x5000a5000a000]
def wb19 : Array (BitVec 64) := #[0xff00f000ff00ff00,0x44008804000800,0x2020200040000000,0x30000c080000,0x200084800000,0xff00f00000000000,0xa000800c000000,0x2222222244004400,0xc300c3000000000,0xc800cc200000,0x666666660000,0xcc20c80000000000,0x11002211000000,0x400a08004000000,0xc00080000a00000,0xa5000000,0x4444004444440044,0x8854000000,0xff008800ff00000,0xcc33cc000000,0xffaaaaaa00000000,0x52001000000,0xf0000000f00,0x8820400000000000,0xf000fa00f000fa0,0xaa00aa0000,0x222222220000,0xcf00cc00cf00cc0,0xa00aa000a00aa0,0xfa00aa00fa00aa0,0xcc000000cc00cc0,0xcc000000000]
def wb20 : Array (BitVec 64) := #[0xf0003000f000300,0xc000c000c000c00,0xffffcccc0000,0x880088008800880,0x880088000000000,0x3c0000003c0000,0x3c0000003c00,0x3c3c3c003c3c3c00,0x3c2828283c282828,0xff0f0000ff0f0000,0x1414000014140000,0xfffffafaffff0000,0xfcfcccccfcfcfcfc,0xf0f0fffff0f0f0f0,0xfcfcf0f0fcfcfcfc,0xaaaa8888aaaaaaaa,0xffaaff00ffaaffaa,0xaaaaffffaaaaaaaa,0xffffffccffff0000,0xfafafafa00000000,0xffff0f00ffff0f00,0xbbbb0000bbbb0000,0xffff4444ffff4444,0xdddd0000dddd0000,0xf000f0f00000,0xccccfcfc0000,0xf000f00000,0x8888aaaa0000,0xcccc0000,0x1428142814280000,0xfffff0f000000000,0xc0c0c0c00000000]
def wb21 : Array (BitVec 64) := #[0x5555000000000000,0xaaaa0000aaaaaaaa,0x4400440044004400,0xcccc888800000000,0xaaaa000000000000,0x142800000000,0xff00000000000000,0x140000001400,0x1428140014281400,0x666644440000,0x3c3c303000000000,0x55aa550000000000,0xc0300000,0x88220000,0x2200220000,0xc000cc00c000cc0,0x2828000028280000,0x50a0000050a00000,0x1122000011220000,0x54a850a054a850a0,0x408040804080408,0x6600000066006600,0x660000000000,0x600060066006600,0x5000850008000,0x4444646444446464,0x6000600000000000,0x6666600066660000,0x4400660044006600,0x6622660066226600,0x444400004444,0xff000000000000]
def wb22 : Array (BitVec 64) := #[0xffffff0000000000,0x44004400cc00cc0,0x842184210000,0x8822882288228822,0x3333000000000000,0x442244220000,0x2020606020206060,0x4400440000220022,0x4422442200000000,0x504000005040000,0x4400400020000000,0xa000a005000500,0xa5a5a5a50000,0x50a0000050a0,0x80080,0x4444444422222222,0x505a0a00505a0a0,0xff00f000000,0x2222222244444444,0x102002004080000,0x3c3c28283c3c2828,0x101100000000000,0x50000250000000,0xf000f00f000000,0xf0f0f000f0f0f0f0,0x55000005000000,0x8800ca00000,0x2200220044000000,0x5a005a00000,0x8844008800,0xffff00f0ffff00f0,0x2020202020202020]
def wb23 : Array (BitVec 64) := #[0xf000f00f000f00,0x2020200044000000,0x303303000080080,0xfca8f888fca80000,0xf0f0f00000000000,0xa584a5840000,0xcccc0000cccccccc,0x1000200000000,0xf000c00c000c00,0xaaaa0000,0xa0a005050000,0x10000010000000,0xfafa0000fafa,0x404000002020000,0x2020202004040404,0xa08004000000,0x444400002020,0x6666666666666666,0x5500aa5500aa00,0xf0f00000f0f0f0f0,0xc000c00000c000c,0x282800002828,0x4444444422220000,0x405808004058080,0xa50000a500000000,0xffffcccc00000000,0x30330300c0cc0c0,0x300300004004000,0x200100000000000,0x242424240000,0x30c8000030c800,0xf0f0000000000000]
def wb24 : Array (BitVec 64) := #[0x800000800,0x8050000000,0x212184840000,0x8484212100000000,0x1428102014281020,0x101101008088080,0x200024200000,0xc80000200000,0x6420600064200000,0x22222020,0xccccffffcccccccc,0xf0f000000000000,0x4420400000000000,0xa000a00000,0xf000f0000f000f0,0x400044200000,0x2020202010101010,0xff00f000ff00f00,0x2020200010000000,0xaaaaffaa0000,0x4400400000200000,0x30000000c0000,0xa0008000080000,0xfcfcf0f000000000,0x23880000238800,0x4400440011001100,0x8822441100000000,0x441188220000,0xc03c0300000,0x5500aa10002000,0xc0300c0300000000,0xffffff000000]
def wb25 : Array (BitVec 64) := #[0xa5a5000000,0xc0cc000,0x2000000080000,0x38083c280000,0xc20080000000000,0x4400400010000000,0xf00000000a0,0x4008000040080,0x4400400020200000,0x4444404020202020,0x50a0000050a0000,0x202101008084040,0x33880000338800,0x55aa55aa55aa55aa,0x101100008088000,0x2420200000000000,0xa080a4a00000,0xa4a0a08000000000,0x202100008084000,0x4000800000000,0x8480200000000000,0x80a4000000,0xcc330000cc330000,0x3c0000003c000000,0x8420800000000000,0xaaaa888800000000,0x2020200004000000,0x55aa55aa0000,0x30030000c08c000,0x50000a50000a00,0x55008844008800,0xc0c0c0c0000]
def wb26 : Array (BitVec 64) := #[0x448800004488,0x100004080000,0x54008800000000,0x22002200aa00aa0,0xa0008004000000,0xc300c300000,0xa000a0000a000a,0x54a8448854a84488,0x102000001020,0xc00080000080000,0xfffff0f00000,0xf0f00000,0x22c8000022c800,0xffaaaaaaffaaffaa,0x5000250000000,0xa000a000a000a0,0x3c28380800000000,0x33cc000033cc00,0x800084200000]
def wordsGet (i : Nat) : Option (BitVec 64) :=
 if i<416 then
  if i<192 then
   if i<96 then
    if i<32 then
     wb0[(i-0)]?
    else
     if i<64 then
      wb1[(i-32)]?
     else
      wb2[(i-64)]?
   else
    if i<128 then
     wb3[(i-96)]?
    else
     if i<160 then
      wb4[(i-128)]?
     else
      wb5[(i-160)]?
  else
   if i<288 then
    if i<224 then
     wb6[(i-192)]?
    else
     if i<256 then
      wb7[(i-224)]?
     else
      wb8[(i-256)]?
   else
    if i<352 then
     if i<320 then
      wb9[(i-288)]?
     else
      wb10[(i-320)]?
    else
     if i<384 then
      wb11[(i-352)]?
     else
      wb12[(i-384)]?
 else
  if i<640 then
   if i<512 then
    if i<448 then
     wb13[(i-416)]?
    else
     if i<480 then
      wb14[(i-448)]?
     else
      wb15[(i-480)]?
   else
    if i<576 then
     if i<544 then
      wb16[(i-512)]?
     else
      wb17[(i-544)]?
    else
     if i<608 then
      wb18[(i-576)]?
     else
      wb19[(i-608)]?
  else
   if i<736 then
    if i<672 then
     wb20[(i-640)]?
    else
     if i<704 then
      wb21[(i-672)]?
     else
      wb22[(i-704)]?
   else
    if i<800 then
     if i<768 then
      wb23[(i-736)]?
     else
      wb24[(i-768)]?
    else
     if i<832 then
      wb25[(i-800)]?
     else
      wb26[(i-832)]?
def w (i : Nat) : BitVec 64 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,3,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121]
def lb1 : Array Nat := #[125,129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249]
def lb2 : Array Nat := #[253,257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377]
def lb3 : Array Nat := #[381,385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,501,505]
def lb4 : Array Nat := #[509,513,517,521,525,529,533,537,541,545,549,553,557,561,565,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633]
def lb5 : Array Nat := #[637,641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,705,709,713,717,721,725,729,733,737,741,745,749,753,757,761]
def lb6 : Array Nat := #[765,769,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,885,889]
def lb7 : Array Nat := #[893,897,901,905,909,913,917,921,925,929,933,937,941,945,949,953,957,961,965,969,973,977,981,985,989,993,997,1001,1005,1009,1013,1017]
def lb8 : Array Nat := #[1021,1025,1029,1033,1037,1041,1045,1049,1053,1057,1061,1065,1069,1073,1077,1081,1085,1089,1093,1097,1101,1105,1109,1113,1117,1121,1125,1129,1133,1137,1141,1145]
def lb9 : Array Nat := #[1149,1153,1157,1161,1165,1169,1173,1177,1181,1185,1189,1193,1197,1201,1205,1209,1213,1217,1221,1225,1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273]
def lb10 : Array Nat := #[1277,1281,1285,1289,1293,1297,1301,1305,1309,1313,1317,1321,1325,1329,1333,1337,1341,1345,1349,1353,1357,1361,1365,1369,1373,1377,1381,1385,1389,1393,1397,1401]
def lb11 : Array Nat := #[1405,1409,1413,1417,1421,1425,1429,1433,1437,1441,1445,1449,1453,1457,1461,1465,1469,1473,1477,1481,1485,1489,1493,1497,1501,1505,1509,1513,1517,1521,1525,1529]
def lb12 : Array Nat := #[1533,1537,1541,1545,1549,1553,1557,1561,1565,1569,1573,1577,1581,1585,1589,1593,1597,1601,1605,1609,1613,1617,1621,1625,1629,1633,1637,1641,1645,1649,1653,1657]
def lb13 : Array Nat := #[1661,1665,1669,1673,1677,1681,1685,1689,1693,1697,1701,1705,1709,1713,1717,1721,1725,1729,1733,1737,1741,1745,1749,1753,1757,1761,1765,1769,1773,1777,1781,1785]
def lb14 : Array Nat := #[1789,1793,1797,1801,1805,1809,1813,1817,1821,1825,1829,1833,1837,1841,1845,1849,1853,1857,1861,1865,1869,1873,1877,1881,1885,1889,1893,1897,1901,1905,1909,1913]
def lb15 : Array Nat := #[1917,1921,1925,1929,1933,1937,1941,1945,1949,1953,1957,1961,1965,1969,1973,1977,1981,1985,1989,1993,1997,2001,2005,2009,2013,2017,2021,2025,2029,2033,2037,2041]
def lb16 : Array Nat := #[2045,2049,2053,2057,2061,2065,2069,2073,2077,2081,2085,2089,2093,2097,2101,2105,2109,2113,2117,2121,2125,2129,2133,2137,2141,2145,2149,2153,2157,2161,2165,2169]
def lb17 : Array Nat := #[2173,2177,2181,2185,2189,2193,2197,2201,2205,2209,2213,2217,2221,2225,2229,2233,2237,2241,2245,2249,2253,2257,2261,2265,2269,2273,2277,2281,2285,2289,2293,2297]
def lb18 : Array Nat := #[2301,2305,2309,2313,2317,2321,2325,2329,2333,2337,2341,2345,2349,2353,2357,2361,2365,2369,2373,2377,2381,2385,2389,2393,2397,2401,2405,2409,2413,2417,2421,2425]
def lb19 : Array Nat := #[2429,2433,2437,2441,2445,2449,2453,2457,2461,2465,2469,2473,2477,2481,2485,2489,2493,2497,2501,2505,2509,2513,2517,2521,2525,2529,2533,2537,2541,2545,2549,2553]
def lb20 : Array Nat := #[2557,2561,2565,2569,2573,2577,2581,2585,2589,2593,2597,2601,2605,2609,2613,2617,2621,2625,2629,2633,2637,2641,2645,2649,2653,2657,2661,2665,2669,2673,2677,2681]
def lb21 : Array Nat := #[2685,2689,2693,2697,2701,2705,2709,2713,2717,2721,2725,2729,2733,2737,2741,2745,2749,2753,2757,2761,2765,2769,2773,2777,2781,2785,2789,2793,2797,2801,2805,2809]
def lb22 : Array Nat := #[2813,2817,2821,2825,2829,2833,2837,2841,2845,2849,2853,2857,2861,2865,2869,2873,2877,2881,2885,2889,2893,2897,2901,2905,2909,2913,2917,2921,2925,2929,2933,2937]
def lb23 : Array Nat := #[2941,2945,2949,2953,2957,2961,2965,2969,2973,2977,2981,2985,2989,2993,2997,3001,3005,3009,3013,3017,3021,3025,3029,3033,3037,3041,3045,3049,3053,3057,3061,3065]
def lb24 : Array Nat := #[3069,3073,3077,3081,3085,3089,3093,3097,3101,3105,3109,3113,3117,3121,3125,3129,3133,3137,3141,3145,3149,3153,3157,3161,3165,3169,3173,3177,3181,3185,3189,3193]
def lb25 : Array Nat := #[3197,3201,3205,3209,3213,3217,3221,3225,3229,3233,3237,3241,3245,3249,3253,3257,3261,3265,3269,3273,3277,3281,3285,3289,3293,3297,3301,3305,3309,4098,4102,4106]
def lb26 : Array Nat := #[4110,4114,4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,4174,4178,4182,4186,4190,4194,4198,4202,4206,4210,4214,4218,4222,4226,4230,4234]
def lb27 : Array Nat := #[4238,4242,4246,4250,4254,4258,4262,4266,4270,4274,4278,4282,4286,4290,4294,4298,4302,4306,4310,4314,4318,4322,4326,4330,4334,4338,4342,4346,4350,4354,4358,4362]
def lb28 : Array Nat := #[4366,4370,4374,4868,4872,4876,4884,4892,4904,4908,4912,4916,4920,4924,4928,4932,4936,4944,4952,4960,4964,4996,5000,5008,5012,5056,5060,5380,5396,5400,5404,5412]
def lb29 : Array Nat := #[5416,5420,5424,5428,5432,5436,5440,5444,5448,5452,5456,5464,5472,5476,5504,5508,5512,5520,5524,5528,5536,5540,5544,5572,5576,5584,5592,5600,5604,5908,5916,5924]
def lb30 : Array Nat := #[5932,5956,5960,5964,5972,5976,5984,5988,6016,6024,6036,6040,6052,6112,6116,6232,6236,6248,6664,6680,6684,6692,6696,6700,6704,6708,6712,6716,6720,6724,6728,6732]
def lb31 : Array Nat := #[6736,6744,6748,6752,6756,6784,6788,6792,6800,6804,6808,6816,6820,6824,6848,6852,6856,6864,6872,6880,6884,6956,6968,6972,6980,6984,7000,7004,7012,7016,7040,7044]
def lb32 : Array Nat := #[7056,7060,7064,7080,7104,7108,7120,7128,7136,7184,7200,7212,7216,7220,7224,7228,7232,7248,7256,7264,7268,7276,7300,7304,7312,7316,7328,7336,7360,7368,7376,7476]
def lb33 : Array Nat := #[7480,7512,7520,7524,7536,7552,7572,7576,7588,7624,7640,7724,7736,7740,7760,7768,7780,7796,7808,7812,7824,7828,7844,7848,7872,7876,7880,7888,7908,8964,8968,8972]
def lb34 : Array Nat := #[8980,8988,9000,9004,9008,9012,9016,9020,9028,9032,9088,9092,9096,9104,9108,9112,9120,9124,9128,9152,9156,9160,9168,9176,9564,9616,9628,9996,10012,10020,10024,10028]
def lb35 : Array Nat := #[10036,10044,10056,10072,10080,10084,10116,10120,10124,10132,10136,10144,10148,10152,10176,10180,10184,10192,10200,10856,10908,11020,11028,11032,11036,11052,11064,11068,11076,11088,11096,11108]
def lb36 : Array Nat := #[11140,11144,11156,11164,11172,11176,11200,11204,11208,11236,11292,11312,11316,11320,11324,11344,11360,11392,11408,11412,11416,11424,11428,11432,11436,11456,11460,11464,11472,11488,11492,11544]
def lb37 : Array Nat := #[11560,11568,11572,11576,11580,11608,11616,11620,11668,11672,11680,11684,11688,11696,11712,11716,11728,11744,11748,11796,11812,11824,11828,11832,11836,11856,11864,11876,11920,11924,11928,11944]
def lb38 : Array Nat := #[11956,11968,11976,11984,11992,12092,12180,12200,12216,12228,12232,12240,12256,13188,13192,13204,13224,13252,13256,13592,13604,13636,13640,13648,13656,13664,13668,13700,13712,13716,13720,13728]
def lb39 : Array Nat := #[13732,13760,13764,13768,13776,13784,13792,13796,14228,14280,14296,14308,14872,14884,14916,14920,14928,14936,14944,14948,14984,15008,15016,15040,15044,15048,15056,15064,15072,15076,15272,15300]
def lb40 : Array Nat := #[15332,15568,15584,15764,15840,15844,16040,16080,16088,4260090,4260106,4325394,4325398,4325626,4325630,4325638,4329722,4329746,4391090,4391094,4391134,4391162,4391166,4395194,4395202,4395258,4399282,4399286,4399290,4399298,4399330,4399354]
def lb41 : Array Nat := #[4399378,4456698,4460794,4464890,4468986,5308434,5308438,5308666,5308682,5374202,5374206,5374214,5378298,5378322,5439738,5443802,5443834,5443850,5447858,5447862,5447894,5447930,5447942,5505274,5509370,5513466,5517562,6357010,6357014,6357242,6357246,6357250]
def lb42 : Array Nat := #[6422778,6422798,6422802,6426874,6426882,6426886,6426890,6426894,6488242,6488246,6488314,6492338,6492342,6492378,6492410,6492426,6496434,6496438,6496442,6496450,6496470,6496506,6496518,6553850,6557946,6562042,6566138,7405818,7405822,7405826,7471122,7471126]
def lb43 : Array Nat := #[7471354,7471374,7471378,7475450,7475458,7475462,7475466,7475470,7536862,7536890,7536894,7540986,7545010,7545014,7545018,7545026,7545058,7545082,7545106,7602426,7606522,7610618,7614714,7614718,7614722,7614726,7614730,7614734,7614738,4505796626,4505796630,4564656306]
def lb44 : Array Nat := #[4564656310,4568850610,4568850614,4631826682,4635959558,4636016890,4640149770,4640223482,4644413690,4648403210,4648468742,5577506834,5577506838,5704458514,5704528122,5708644606,5708718330,5711798546,5712908538,5715984638,5717098746,6780293386,6780297478,6797005066,6798053638,7853052154,7857242362,7861448954,7865639162]
def labelsGet (i : Nat) : Option Nat :=
 if i<704 then
  if i<352 then
   if i<160 then
    if i<64 then
     if i<32 then
      lb0[(i-0)]?
     else
      lb1[(i-32)]?
    else
     if i<96 then
      lb2[(i-64)]?
     else
      if i<128 then
       lb3[(i-96)]?
      else
       lb4[(i-128)]?
   else
    if i<256 then
     if i<192 then
      lb5[(i-160)]?
     else
      if i<224 then
       lb6[(i-192)]?
      else
       lb7[(i-224)]?
    else
     if i<288 then
      lb8[(i-256)]?
     else
      if i<320 then
       lb9[(i-288)]?
      else
       lb10[(i-320)]?
  else
   if i<512 then
    if i<416 then
     if i<384 then
      lb11[(i-352)]?
     else
      lb12[(i-384)]?
    else
     if i<448 then
      lb13[(i-416)]?
     else
      if i<480 then
       lb14[(i-448)]?
      else
       lb15[(i-480)]?
   else
    if i<608 then
     if i<544 then
      lb16[(i-512)]?
     else
      if i<576 then
       lb17[(i-544)]?
      else
       lb18[(i-576)]?
    else
     if i<640 then
      lb19[(i-608)]?
     else
      if i<672 then
       lb20[(i-640)]?
      else
       lb21[(i-672)]?
 else
  if i<1056 then
   if i<864 then
    if i<768 then
     if i<736 then
      lb22[(i-704)]?
     else
      lb23[(i-736)]?
    else
     if i<800 then
      lb24[(i-768)]?
     else
      if i<832 then
       lb25[(i-800)]?
      else
       lb26[(i-832)]?
   else
    if i<960 then
     if i<896 then
      lb27[(i-864)]?
     else
      if i<928 then
       lb28[(i-896)]?
      else
       lb29[(i-928)]?
    else
     if i<992 then
      lb30[(i-960)]?
     else
      if i<1024 then
       lb31[(i-992)]?
      else
       lb32[(i-1024)]?
  else
   if i<1248 then
    if i<1152 then
     if i<1088 then
      lb33[(i-1056)]?
     else
      if i<1120 then
       lb34[(i-1088)]?
      else
       lb35[(i-1120)]?
    else
     if i<1184 then
      lb36[(i-1152)]?
     else
      if i<1216 then
       lb37[(i-1184)]?
      else
       lb38[(i-1216)]?
   else
    if i<1344 then
     if i<1280 then
      lb39[(i-1248)]?
     else
      if i<1312 then
       lb40[(i-1280)]?
      else
       lb41[(i-1312)]?
    else
     if i<1376 then
      lb42[(i-1344)]?
     else
      if i<1408 then
       lb43[(i-1376)]?
      else
       lb44[(i-1408)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 11)) % 2048)).getD 0
def vb0 : Array View := #[
⟨w 838,⟨1,by decide⟩,w 790,[w 344,w 345,w 86],3,hints 0xe3dc2b908b6e3dc2b90⟩,
⟨w 756,⟨2,by decide⟩,w 841,[w 298,w 282,w 71],3,hints 0x4e41c2b908eae41c2b90⟩,
⟨w 784,⟨4,by decide⟩,w 786,[w 342,w 316,w 70],3,hints 0x70460641594304606415⟩,
⟨w 793,⟨8,by decide⟩,w 805,[w 269,w 266,w 72],3,hints 0x904e0641596b04e06415⟩,
⟨w 603,⟨7,by decide⟩,w 833,[w 220,w 116,w 114],3,hints 0x1724dc839091b261c8390⟩,
⟨w 57,⟨13,by decide⟩,w 769,[w 330,w 65,w 108],3,hints 0x251a60ac158c31aa0ac15⟩,
⟨w 38,⟨6,by decide⟩,w 610,[w 275,w 314,w 70],3,hints 0x270be164319470be16431⟩,
⟨w 52,⟨9,by decide⟩,w 468,[w 242,w 226,w 86],3,hints 0x28ff1fabfd8beff1fabfd⟩,
⟨w 47,⟨6,by decide⟩,w 400,[w 350,w 246,w 71],3,hints 0x2af15df3c58f0f15df3c5⟩,
⟨w 33,⟨9,by decide⟩,w 714,[w 274,w 389,w 72],3,hints 0x2d08e0fc2496d08e0fc24⟩,
⟨w 56,⟨7,by decide⟩,w 595,[w 255,w 64,w 110],3,hints 0x3b2a1c83909492b5c8390⟩,
⟨w 607,⟨13,by decide⟩,w 224,[w 340,w 113,w 115],3,hints 0x4912e0ac1588f1320ac15⟩,
⟨w 40,⟨42,by decide⟩,w 475,[w 209,w 271,w 195],3,hints 0x4b2166048590f21660485⟩,
⟨w 37,⟨37,by decide⟩,w 403,[w 312,w 234,w 189],3,hints 0x4d1aa56c6a8e11aa56c6a⟩,
⟨w 829,⟨9,by decide⟩,w 224,[w 285,w 65,w 109],3,hints 0x5b12e0ac158871320ac15⟩,
⟨w 554,⟨16,by decide⟩,w 775,[w 208,w 267,w 96],3,hints 0x5cea9d3baa8f8ea9d3baa⟩,
⟨w 746,⟨16,by decide⟩,w 751,[w 306,w 387,w 95],3,hints 0x5ef8def3e48c4f8def3e4⟩,
⟨w 711,⟨1,by decide⟩,w 788,[w 215,w 254,w 72],3,hints 0x60e9dce3aa966e9dce3aa⟩,
⟨w 715,⟨8,by decide⟩,w 836,[w 353,w 351,w 86],3,hints 0x62f8deb3e48bcf8deb3e4⟩,
⟨w 450,⟨4,by decide⟩,w 501,[w 241,w 244,w 71],3,hints 0x64ea9ce3aa8ecea9ce3aa⟩,
⟨w 750,⟨2,by decide⟩,w 826,[w 238,w 210,w 70],3,hints 0x66f79eb3e4940f79eb3e4⟩,
⟨w 616,⟨36,by decide⟩,w 804,[w 332,w 71,w 245],3,hints 0x69216414859bb21641485⟩,
⟨w 406,⟨37,by decide⟩,w 487,[w 354,w 152,w 217],3,hints 0x6b1aa36c6a9c91aa36c6a⟩,
⟨w 448,⟨32,by decide⟩,w 824,[w 186,w 190,w 227],3,hints 0x6d31e634c89bb31e634c8⟩,
⟨w 706,⟨16,by decide⟩,w 850,[w 178,w 179,w 225],3,hints 0x6eea9f23aa764ea9f23aa⟩,
⟨w 504,⟨34,by decide⟩,w 815,[w 70,w 236,w 324],3,hints 0x712b2544ad9bb2b2544ad⟩,
⟨w 712,⟨33,by decide⟩,w 780,[w 212,w 72,w 251],3,hints 0x732fe5ecc09bb2fe5ecc0⟩,
⟨w 773,⟨7,by decide⟩,w 219,[w 250,w 112,w 111],3,hints 0x81249c839091d261c8390⟩,
⟨w 800,⟨24,by decide⟩,w 821,[w 295,w 296,w 175],3,hints 0x82f92123e47cef92123e4⟩,
⟨w 798,⟨32,by decide⟩,w 600,[w 359,w 228,w 185],3,hints 0x85216404859b721640485⟩,
⟨w 796,⟨20,by decide⟩,w 599,[w 360,w 239,w 159],3,hints 0x86eaa18baa75eeaa18baa⟩,
⟨w 771,⟨32,by decide⟩,w 820,[w 376,w 333,w 184],3,hints 0x892aa544ad9d12aa544ad⟩
]
def vb1 : Array View := #[
⟨w 770,⟨18,by decide⟩,w 612,[w 303,w 233,w 200],3,hints 0x8af15f23c5794f15f23c5⟩,
⟨w 795,⟨17,by decide⟩,w 596,[w 232,w 253,w 169],3,hints 0x8cea9febaa762ea9febaa⟩,
⟨w 794,⟨32,by decide⟩,w 631,[w 270,w 327,w 166],3,hints 0x8f2fe5e4c09b92fe5e4c0⟩,
⟨w 760,⟨32,by decide⟩,w 496,[w 264,w 230,w 202],3,hints 0x911a633c6a9e91a633c6a⟩,
⟨w 811,⟨6,by decide⟩,w 219,[w 382,w 64,w 107],3,hints 0x9f249c839091b261c8390⟩,
⟨w 765,⟨18,by decide⟩,w 774,[w 160,w 235,w 379],3,hints 0xa0ea9f23aa764ea9f23aa⟩,
⟨w 837,⟨20,by decide⟩,w 462,[w 240,w 194,w 243],3,hints 0xa2ea9f23aa764ea9f23aa⟩,
⟨w 732,⟨21,by decide⟩,w 629,[w 371,w 173,w 355],3,hints 0xa4f45e7bd08b2f45e7bd0⟩,
⟨w 709,⟨17,by decide⟩,w 783,[w 213,w 177,w 214],3,hints 0xa6ea9f23aa764ea9f23aa⟩,
⟨w 849,⟨10,by decide⟩,w 480,[w 51,w 49,w 54,w 40],5,hints 0xeaea9d3baa74aea9d3baa8f2ea9d3baa74aea9d3baa⟩,
⟨w 754,⟨9,by decide⟩,w 625,[w 17,w 57,w 11,w 12],5,hints 0x15cf8e09be37aef91edbe4886f8e09be37aef91edbe4⟩,
⟨w 762,⟨6,by decide⟩,w 611,[w 56,w 18,w 13,w 14],5,hints 0x1cae41ef39070ee41c6b9091ae41ef39070ee41c6b90⟩,
⟨w 736,⟨8,by decide⟩,w 614,[w 52,w 34,w 32,w 44],5,hints 0x20f1a9f1be47acf5df1be48bf1a9f1be47acf5df1be4⟩,
⟨w 722,⟨2,by decide⟩,w 737,[w 38,w 53,w 46,w 39],5,hints 0x2532adef3e17acf69f23e49472adef3e17acf69f23e4⟩,
⟨w 782,⟨4,by decide⟩,w 622,[w 48,w 47,w 50,w 30],5,hints 0x296eaa423aa738ea9cf3aa8f0eaa423aa738ea9cf3aa⟩,
⟨w 720,⟨5,by decide⟩,w 621,[w 42,w 43,w 55,w 37],5,hints 0x2daf8def3e37b6f8def3e48b8f8def3e37b6f8def3e4⟩,
⟨w 719,⟨1,by decide⟩,w 808,[w 36,w 33,w 41,w 31],5,hints 0x31ee9e5f3a7738ea9d1baa96ce9e5f3a7738ea9d1baa⟩,
⟨w 378,⟨32,by decide⟩,w 619,[w 74,w 82,w 81,w 85],5,hints 0x3392165fc85901216414859bb2165fc8590121641485⟩,
⟨w 372,⟨32,by decide⟩,w 817,[w 88,w 78,w 76,w 77],5,hints 0x3531a633c6a9511a633c6a9bb1a633c6a9511a633c6a⟩,
⟨w 716,⟨16,by decide⟩,w 816,[w 73,w 87,w 79,w 83],5,hints 0x36cf8dd53aa7bcf91d53aa764f8dd53aa7bcf91d53aa⟩,
⟨w 421,⟨16,by decide⟩,w 617,[w 89,w 80,w 84,w 90],5,hints 0x386ea9d3baa7c8ea9d3baa764ea9d3baa7c8ea9d3baa⟩,
⟨w 69,⟨33,by decide⟩,w 519,[w 139,w 144,w 207,w 132],4,hints 0x38d1324ac4c8a513236c4c9bb1324ac4c8a513236c4c⟩,
⟨w 66,⟨34,by decide⟩,w 848,[w 158,w 170,w 131,w 156],4,hints 0x3931322744c9251322744c9bb1322744c9251322744c⟩,
⟨w 45,⟨33,by decide⟩,w 391,[w 31,w 105,w 104,w 154],4,hints 0x39939655cac9512a656cad9bb37a55cac9512a656cad⟩,
⟨w 35,⟨36,by decide⟩,w 419,[w 101,w 100,w 30,w 126],4,hints 0x39f1aa34c6a9cf1aa34c6a9bb1aa34c6a9c11aa34c6a⟩,
⟨w 827,⟨17,by decide⟩,w 418,[w 149,w 153,w 164,w 98],4,hints 0x3a4e41d53908a4e41d5390764e41d5390832e41d5390⟩,
⟨w 410,⟨18,by decide⟩,w 803,[w 151,w 182,w 137,w 103],4,hints 0x3aae42273907c8e41f2390764e42273907c8e41f2390⟩,
⟨w 405,⟨20,by decide⟩,w 730,[w 143,w 148,w 183,w 106],4,hints 0x3b0ea9f1baa75aea9e3baa764ea9f1baa75aea9e3baa⟩,
⟨w 618,⟨17,by decide⟩,w 399,[w 161,w 140,w 130,w 117],4,hints 0x3b6eadd53aa7bceadd53aa764eadd53aa7bceadd53aa⟩,
⟨w 407,⟨3,by decide⟩,w 409,[w 99,w 102,w 75,w 97],4,hints 0x3d113a2944e720e41c83908991322644c720e41c8390⟩,
⟨w 6,⟨32,by decide⟩,w 416,[w 29,w 27,w 24,w 26,w 19],6,hints 0x41313225c4c92b13225c4c92513225c4c92b13225c4c9bb13225c4c92b13225c4c92513225c4c92b13225c4c⟩,
⟨w 753,⟨1,by decide⟩,w 776,[w 21,w 9,w 8,w 16,w 45],6,hints 0x47eeadd3ba87bceadd3ba8738e75d53aa746e91d53aa944eadd3ba87bceadd3ba8738e75d53aa746e91d53aa⟩
]
def vb2 : Array View := #[
⟨w 411,⟨0,by decide⟩,w 541,[w 550,w 174,w 509,w 510,w 372],6,hints 0x6def8dd33a87bcf8dd33a8738e79d53aa746e95d53aa8b8f8dd33a87bcf8dd33a8738e79d53aa746e95d53aa⟩,
⟨w 813,⟨1,by decide⟩,w 512,[w 60,w 62,w 68,w 58,w 69],6,hints 0x4a6e3dd3b8f8a4e3dd3b8f70ae41c3b90710e41c639087ee3dd3b8f884e3dd3b8f70ae41c3b90710e41c6390⟩,
⟨w 430,⟨2,by decide⟩,w 514,[w 63,w 67,w 61,w 59,w 66],6,hints 0x4cee42273907bce41f039070ae41c3390712e41c5b9087ee42203907bce41f039070ae41c3390712e41c5b90⟩,
⟨w 521,⟨0,by decide⟩,w 523,[w 707,w 491,w 171,w 822,w 378],6,hints 0x6dcea9d3baa7b8ea9d3baa738ea9d3baa74aea9d3baa8f2ea9d3baa7b8ea9d3baa738ea9d3baa74aea9d3baa⟩,
⟨w 466,⟨4,by decide⟩,w 494,[w 10,w 7,w 20,w 15,w 35],6,hints 0x53aea9f1baa75aea9e3baa738ea9cf3aa73eea9d0baa8b8ea9f1baa75aea9e3baa738ea9cf3aa73eea9d0baa⟩,
⟨w 490,⟨16,by decide⟩,w 500,[w 22,w 23,w 28,w 25,w 5],6,hints 0x57ce41c7b9074ee41c7b907bce41c7b9074ee41c7b90764e41c7b9074ee41c7b907bce41c7b9074ee41c7b90⟩,
⟨w 401,⟨0,by decide⟩,w 739,[w 1,w 3,w 4,w 2,w 0,w 6],8,hints 0x678e41c7b9074ee41c7b907bce41c7b9074ee41c7b9070ae41c7b9070ee41c7b90712e41c7b9071ae41c7b9087ee41c7b9074ee41c7b907bce41c7b9074ee41c7b9070ae41c7b9070ee41c7b90712e41c7b9071ae41c7b90⟩
]
def viewsGet (i : Nat) : Option View :=
 if i<32 then
  vb0[(i-0)]?
 else
  if i<64 then
   vb1[(i-32)]?
  else
   vb2[(i-64)]?
def nb0 : Array Node := #[
⟨0,3,[w 344,w 345,w 86],hints 0x70b355c2cdd8b716e6ecd59bae162db8571f16dc7c699ab1aa34c5b8d2e3e6ab8f8d2e15c838f9bae41c7b8571f1a66ec69⟩,
⟨1,3,[w 298,w 282,w 71],hints 0x70b3bdc2cf68eb1d67b4ef9ece163ab857211d5c84859df21642c7590ae4277b9090ae15c7b909ece41c83857212167b485⟩,
⟨2,3,[w 342,w 316,w 70],hints 0x81935e064dd9432866ecd79bb03250c0c82328608ca89af2b6544a19510466bc119510320ac119bb05608c0c8232a26eca8⟩,
⟨3,3,[w 269,w 266,w 72],hints 0x8193ca064f696b2d67b4f29ed0325ac0c8272d609cbf9e53025fcb597f04e7941397f0320ac139ed05609c0c8272fe7b4bf⟩,
⟨4,1,[w 116,w 605],hints 0x200400801⟩,
⟨4,2,[w 116,w 516,w 114],hints 0x24c498926015c648d934e31c8390⟩,
⟨4,2,[w 362,w 116,w 114],hints 0x1c848d7d2e424c498926fbdc6390⟩,
⟨4,2,[w 361,w 116,w 114],hints 0x1c849d7d2e424c498926e424d390⟩,
⟨4,1,[w 723,w 114],hints 0x200400801⟩,
⟨4,2,[w 356,w 116,w 114],hints 0x1c849893ae41f7c98926e4004b90⟩,
⟨4,3,[w 220,w 116,w 114],hints 0x720e69c849d91b2364eb9a730e4246b900152364c49373526249c8d926021cd3ef926f69f2007720e40033da71924dc8390⟩,
⟨5,1,[w 65,w 492],hints 0x200400801⟩,
⟨5,2,[w 65,w 530,w 108],hints 0x23546a8d203207c618e303e0ac15⟩,
⟨5,2,[w 544,w 65,w 108],hints 0x20ac6186b0563546a8d30ee07c15⟩,
⟨5,2,[w 506,w 65,w 108],hints 0x20ac7286b0563546a8d305638c15⟩,
⟨5,1,[w 549,w 108],hints 0x200400801⟩,
⟨5,2,[w 551,w 65,w 108],hints 0x20ac6a8e50561dc6a8d305408415⟩,
⟨5,3,[w 330,w 65,w 108],hints 0x82b07a0ac728c31863941e83305630c150231863546983d1aa34c618d203e0f43b8d30b61880e82b05406c2d81f1a60ac15⟩,
⟨6,3,[w 275,w 314,w 70],hints 0x859362164dd94728e6ecd89bb0b251c2c85f28e17ca89b12b6544a39510be6c42f9510b218c2f9bb0c617c2c85f2a26eca8⟩,
⟨7,3,[w 242,w 226,w 86],hints 0x7eb369facdd8bf17e6ecda9bafd62fbf57f917dfe4699b51aa34c5f8d2ff26d3fc8d2fd5febfc9baff5fe3f57f91a66ec69⟩,
⟨8,3,[w 350,w 246,w 71],hints 0x77d3c5df4f68f11e27b4f19ecefa3c3be78b1e1e2c859e321642c7890af1678bc590aef9e23c59ecf15e2bbe78b2167b485⟩,
⟨9,3,[w 274,w 389,w 72],hints 0x83f3ce0fcf696d2da7b4f39ed07e5b41f8472da11cbf9e73025fcb697f08e79c2397f07e124239ed09211c1f8472fe7b4bf⟩,
⟨10,1,[w 64,w 552],hints 0x200400801⟩,
⟨10,2,[w 64,w 546,w 110],hints 0x256cad95005dc6ca495ee35c8390⟩,
⟨10,2,[w 553,w 64,w 110],hints 0x1c84a4802e4256cad951015c6b90⟩,
⟨10,2,[w 555,w 64,w 110],hints 0x1c84b2802e4256cad950e4257b90⟩,
⟨10,1,[w 604,w 110],hints 0x200400801⟩,
⟨10,2,[w 356,w 64,w 110],hints 0x1c84ad964e4202cad950e400db90⟩,
⟨10,3,[w 255,w 64,w 110],hints 0x720e69c84b29492925939a730e425239003929256ca87352b6544a4950069cd405950fddfe819720e400c3f771b2a1c8390⟩,
⟨11,1,[w 113,w 390],hints 0x200400801⟩,
⟨11,2,[w 113,w 696,w 115],hints 0x22644c89607a07c478a703e0ac15⟩,
⟨11,2,[w 428,w 113,w 115],hints 0x20ac478670562644c8970e207c15⟩
]
def nb1 : Array Node := #[
⟨11,2,[w 819,w 113,w 115],hints 0x20ac558670562644c89705629c15⟩,
⟨11,1,[w 846,w 115],hints 0x200400801⟩,
⟨11,2,[w 743,w 113,w 115],hints 0x20ac4c8ab0561c44c89705411415⟩,
⟨11,3,[w 340,w 113,w 115],hints 0x82b0720ac5588f11e2ac1c82d05623c1504711e2644b83913225c478960860e4388970b61882082b0540fc2d81f12e0ac15⟩,
⟨12,3,[w 209,w 271,w 195],hints 0x98130e604e290f21e714c398330243cc090b21e42ce498730e7248790d21661c8590b38a42ce4981302724e29c921660485⟩,
⟨13,3,[w 312,w 234,w 189],hints 0x95b2c656cf98e11c27ccb195d2b6384ad8d51c2354fc9632c67e4708dd1aa58c6a8d53e6354fc95b2b67e4f99f91aa56c6a⟩,
⟨14,1,[w 65,w 439],hints 0x200400801⟩,
⟨14,2,[w 65,w 557,w 109],hints 0x22644c89609e05c438ad02e0ac15⟩,
⟨14,2,[w 768,w 65,w 109],hints 0x20ac438670562644c8970ee05c15⟩,
⟨14,2,[w 533,w 65,w 109],hints 0x20ac578670562644c8970562b415⟩,
⟨14,1,[w 726,w 109],hints 0x200400801⟩,
⟨14,2,[w 525,w 65,w 109],hints 0x20ac4c8af0561dc4c89705415c15⟩,
⟨14,3,[w 285,w 65,w 109],hints 0x82b07a0ac5788710e2bc1e82d05621c1505910e2644b83d13225c438960aa0f43b8970ae1882982b0541442b81712e0ac15⟩,
⟨15,3,[w 208,w 267,w 96],hints 0x74f2e5d3cbf8f91f25fcb997ee9e3e3a77551f1d548597321642c7c90aeaa5cbaa90ae9dd4baa97eea9d53a77552165fc85⟩,
⟨16,3,[w 306,w 387,w 95],hints 0x7bd299ef4a88c518a544a6950f7a313de7c7189f1c6994d1aa34c628d2f8e533e38d2f79f23e3950f91f1bde7c71a654469⟩,
⟨17,3,[w 215,w 254,w 72],hints 0x7393b9ce4f69672ce7b4ee9ece7259b9c74f2cdd3cbf9dd3025fcb397ee9e773a797ee71d53a79ecea9d3b9c74f2fe7b4bf⟩,
⟨18,3,[w 353,w 351,w 86],hints 0x7ad365eb4dd8bd17a6ecd99baf5a2f3d67c7179f1c699b31aa34c5e8d2f8e6cbe38d2f59f23e39baf91f1bd67c71a66ec69⟩,
⟨19,3,[w 241,w 244,w 71],hints 0x7393c1ce4f68ed1da7b4f09ece723b39c7551d9d54859e121642c7690aeaa783aa90ae71d4baa9ecea9d539c7552167b485⟩,
⟨20,3,[w 238,w 210,w 70],hints 0x7ad359eb4dd9412826ecd69baf5a503d67bd281ef4a89ad2b6544a0950f7a6b3de950f59f23de9baf91ef3d67bd2a26eca8⟩,
⟨21,3,[w 332,w 71,w 245],hints 0x9053da414fa9bb3767d4f69f520a6ec8290b37642ce49ed392724dd9c92167b4859c920a424859f521642c8290b3927d4e4⟩,
⟨22,3,[w 354,w 152,w 217],hints 0x8db3da36ce69c9392734f69bf1b67246d8d53da354fc9c93927e4f69f91aa7246a8d51b6354fc9cd39a7e46d8d71aa7346a⟩,
⟨23,3,[w 186,w 190,w 227],hints 0x98d3da634f79bb3767bcf69ef31a6ecc698f37663ce19ed39270cdd9c331e7b4c79c331a644c79ef32263cc698f3867bce1⟩,
⟨24,3,[w 178,w 179,w 225],hints 0x7c8fb5f24c6764eca633ed7caf91d93e4754ec9d54c77dafb663bb275cea9f6baa755319d54c77c8f9263cc698eea9f23aa⟩,
⟨25,3,[w 70,w 236,w 324],hints 0x9513da544f99bb3767ccf69f32a26eca8959376564e39ed39271cdd9c72b27b4ac9c72a256cac9f32b6564a895938e7cce3⟩,
⟨26,3,[w 212,w 72,w 251],hints 0x97b3da5ecf89bb3767c4f69f12f66ecbd97f3765fce29ed392714dd9c52fe7b4bf9c52f6604bf9f13025fcbd97f38a7c4e2⟩,
⟨27,1,[w 112,w 725],hints 0x200400801⟩,
⟨27,2,[w 112,w 814,w 111],hints 0x24c4989240e9c6c8e932e35c8390⟩,
⟨27,2,[w 526,w 112,w 111],hints 0x1c848e800e424c498925011c6b90⟩,
⟨27,2,[w 361,w 112,w 111],hints 0x1c849d800e424c498924e424cb90⟩,
⟨27,1,[w 515,w 111],hints 0x200400801⟩,
⟨27,2,[w 527,w 112,w 111],hints 0x1c849893ae4202498924e401f390⟩,
⟨27,3,[w 250,w 112,w 111],hints 0x720e65c849d91d23a4eb9972ee424739007f23a4c4927332624948e9240f5ccc04924fddfe83c720e401dbf771b249c8390⟩
]
def nb2 : Array Node := #[
⟨28,3,[w 295,w 296,w 175],hints 0x84909a124677cef9e33c2684b091f3c247c8f9df246984d09a34be77caf92133e47c919df246984909234c678d2f92123e4⟩,
⟨29,3,[w 359,w 228,w 185],hints 0x90141a405079b736e83d06a0f2026dc8090b36e42ce4a0d392724db9c9216834859c920242485a0f21642c8090b39283ce4⟩,
⟨30,3,[w 360,w 239,w 159],hints 0x8630de18c8075eebe404378650c5d7c31754ebdd548586f0de42baf75ceaa1bbaa755201d54858630c642c8090aeaa18baa⟩,
⟨31,3,[w 376,w 333,w 184],hints 0x9513d6544f99d13a27ccf59f32a2744a89553a2554e99eb3aa74ce89d32aa7acaa9d32a256caa9f32b6554a89553a67cce9⟩,
⟨32,3,[w 303,w 233,w 200],hints 0x7c8fadf24a8794f2a543eb7caf91e53e478af29e2caa7d6fae553ca790f15f5bc578b2a1e2caa7c8f92554a8954f15f23c5⟩,
⟨33,3,[w 232,w 253,w 169],hints 0x7fb00dfecbc762ec65e4037fcff5d8bfd754ec5d54bf80700e5fbb175ceaa01baa7552f1d54bf7faff65fcbc97eea9febaa⟩,
⟨34,3,[w 270,w 327,w 166],hints 0x9793fa5e4ff9b93727fcfe9ff2f26e4bc97f3725fce29fd392714dc9c52fe7f4bf9c52f2604bf9ff3025fcbc97f38a7fce2⟩,
⟨35,3,[w 264,w 230,w 202],hints 0x8cf40e33d049e93d282503a0919e7a4678d33d234cfca073f67e4f49f91a681c699f919e35469a091aa34c678d33f2824fc⟩,
⟨36,1,[w 64,w 404],hints 0x200400801⟩,
⟨36,2,[w 64,w 818,w 107],hints 0x24c498924125c648d934e31c8390⟩,
⟨36,2,[w 362,w 64,w 107],hints 0x1c848d800e424c498925015c6390⟩,
⟨36,2,[w 764,w 64,w 107],hints 0x1c849e800e424c498924e424d390⟩,
⟨36,1,[w 529,w 107],hints 0x200400801⟩,
⟨36,2,[w 531,w 64,w 107],hints 0x1c849893ce4202c98924e4026b90⟩,
⟨36,3,[w 382,w 64,w 107],hints 0x720e69c849e91b2364f39a72ee4246b9009d2364c4927352624948d924131cd405924fd9fe84b720e40253f6719249c8390⟩,
⟨37,3,[w 160,w 235,w 379],hints 0x7c8fb5f24a8764eca543ed7cef91d93e4754ec9d54ac7dafb6563b2760ea9f6baa7552a1d54ac7c8f92564a8958ea9f23aa⟩,
⟨38,3,[w 240,w 194,w 243],hints 0x7c8fb5f2482764eca413ed7d0f91d93e4754ec9d54857dafb642bb2762ea9f6baa755209d54857c8f9242c8290aea9f23aa⟩,
⟨39,3,[w 371,w 173,w 355],hints 0x79f1cde7c748b31663a4738e8f3e2cbcf7a31cde8c5a8b31662d4738b0f462cbd18b51d22d3d179ef3de8c747a1169e7bd0⟩,
⟨40,3,[w 213,w 177,w 214],hints 0x7c8fb5f24bd764eca5ebed7ccf91d93e4754ec9d54bf7dafb65fbb275eea9f6baa7552f5d54bf7c8f925fcbd97eea9f23aa⟩,
⟨41,2,[w 223,w 145,w 40],hints 0x7551e9db3aa74b21642ba590aea9d2baa⟩,
⟨41,2,[w 145,w 385,w 54],hints 0x90ae963eba5752ea9d54c97552163dbaa⟩,
⟨41,3,[w 145,w 380,w 54,w 40],hints 0x1d2c7a8fae964248590a155d285474b215d547a8f6ea9d2baa755325d33aa⟩,
⟨41,4,[w 145,w 51,w 49,w 54,w 40],hints 0xe963cc7c74b3023ccbf8f2e9643ba597f21242c8596ee9661ba590b2165f85698b1e662c7974b21dd2c8774ee9dd53aa⟩,
⟨41,3,[w 51,w 49,w 532,w 40],hints 0x74b1e63e3a574f1e63dba774ae9dd3cbf75521642baa74aea9d548574eea9d5485⟩,
⟨41,3,[w 223,w 51,w 49,w 40],hints 0x74f1e63dba77552de3cbaa752ea9d505474b1f23cba597ee9dd2ba790aea9d2baa⟩,
⟨41,3,[w 51,w 49,w 385,w 54],hints 0x8f2e963e3a574ae9dd3cc974f1e63dba774aea9d54cb7552163cbaa74eea9d5055⟩,
⟨41,4,[w 51,w 49,w 380,w 54,w 40],hints 0xe963cc7c74b1e5a4c790b4e942cba50b0e9e3cc7b74ee95d3ba79932fdd3baa96f1e5d53a5754eaa65c85754e9dd5056⟩,
⟨41,4,[w 408,w 51,w 49,w 54,w 40],hints 0xe963cc7c74b3023ccbf8f2e9643ba597eeaa5bc79754e95d53aa996e99d54bf8f32de3ccb790ee9643ba574ee9e42baa⟩,
⟨41,4,[w 524,w 51,w 49,w 54,w 40],hints 0xe963cc7c74ae9e3cc7b74ee95d3ba799321242c8596ee9661ba590ae99d3c8596f1e65bc79986e9661ba597ee9dd53aa⟩,
⟨41,3,[w 96,w 357,w 51,w 49],hints 0x74f2fdd3c8574ee95d3cbf754eaa3cba78f6e9e42c8490b2e63e3a5⟩,
⟨41,4,[w 357,w 51,w 49,w 54,w 40],hints 0x17a3ccb98f2e9e3cc7b74f2fdd3ba797f21242c8597121661c8674f2fdd3c856991e5a4c7974ae95d3cbf74f2fdd53aa⟩,
⟨41,4,[w 51,w 49,w 54,w 812,w 40],hints 0x11e65bc7996ee963cc7c74b30dd2ba78f31edd3cbf74ee9e5fba574ee9e5fbaa96f1e5d5485754e95d548674eea9d54bf⟩
]
def nb3 : Array Node := #[
⟨41,3,[w 51,w 766,w 54,w 40],hints 0x74b1ee5cba574f3023dba774ae9dd3cbf7551ea3dbaa74aea9d54cb74eea9d54bf⟩,
⟨41,2,[w 96,w 51,w 289],hints 0x752ea9d54858f8e9e5fba790aeaa42baa⟩,
⟨41,3,[w 51,w 289,w 54,w 40],hints 0xc51ee3e47c74f1ee5fba774ae9dd3cbf75521642baa748ea9d548574eea9d5485⟩,
⟨41,3,[w 373,w 96,w 51,w 49],hints 0x1d4baa7552fe3cba78f6e9e5cbaa8f2ea8313a774ae9e42baa74b1f23cba5⟩,
⟨41,4,[w 373,w 51,w 49,w 54,w 40],hints 0x1923ccb98f2e9e3cc7b74f2fdd3ba797eeaa5bc79754e91d54c374eea9d54bf8f32de3ccb774ae9431ba70c2e9e42baa⟩,
⟨41,3,[w 51,w 535,w 54,w 40],hints 0x74b1e63e3a574f1e63dba774ae9dd3cbf75521642baa74aea9d548574eea9d5485⟩,
⟨41,3,[w 538,w 51,w 54,w 40],hints 0x74b1e63e3a590921642cb874ae91d2c8574f1e63dba774ae9dd3cbf754ea9d3c85⟩,
⟨41,4,[w 540,w 51,w 49,w 54,w 40],hints 0xe963cc7c74ae9e3cc7b74ee95d3ba797f21242c85970e91d2c8574f2fdd3c856991e5a4c79986e9433ba70cce9dd53aa⟩,
⟨41,3,[w 96,w 51,w 335,w 49],hints 0x74ee9e42baa755215d2baa7552163e4c08f71f25cba590aeaa42baa⟩,
⟨41,4,[w 51,w 335,w 49,w 54,w 40],hints 0x1a63cc7c8f93023cc7b8f72fe43cc16991e5a4c7974ae95d3ba775521642baa90aea9d548590aea9d548590aea9d5485⟩,
⟨41,4,[w 51,w 49,w 54,w 443,w 40],hints 0x12de3ccb78f2e963ccb974b21dd2ba78f32ddd3cbf74ee95d3cc175521642baa90aea9d548574aea9d548574eea9d5485⟩,
⟨41,3,[w 844,w 49,w 54,w 40],hints 0x74b1e63e3a574f1e63dba774ae9dd3cc975521642baa74aea9d548574eea9d5485⟩,
⟨41,2,[w 96,w 383,w 49],hints 0x752ea9d54858f8e9e5fba790aeaa42baa⟩,
⟨41,3,[w 383,w 49,w 54,w 40],hints 0xdb1e63e47c74f1e65fba7742e9dd3cbf75521642baa74aea9d548574eea9d5485⟩,
⟨41,3,[w 287,w 96,w 51,w 49],hints 0x1d4baa7552163e3a796ee9e42baa90aeaa5fba70daea9d2baa74b1f25bba5⟩,
⟨41,4,[w 287,w 51,w 49,w 54,w 40],hints 0x1be3cc7c8f8e9e3ccb774ee85d3c8775521642baa90aea9d548574eea9d548596f1e65bc7974ae965fba70dcea8363aa⟩,
⟨41,3,[w 792,w 49,w 54,w 40],hints 0x74b1e63e3a574f1e63dba774ae9dd3cbf75521642baa74aea9d548574eea9d5485⟩,
⟨41,3,[w 444,w 49,w 54,w 40],hints 0x74b1e65cba59811e63dc7b74ae85d2cbf75521642baa74aea9d548574eea9d5485⟩,
⟨41,4,[w 446,w 51,w 49,w 54,w 40],hints 0xe963ccb974b3023cc7b8f6e85d2cbf75521642baa74aea9d548590aea9d54856991e5a4c7990ee95d3ba70e4ea838baa⟩,
⟨41,4,[w 96,w 51,w 49,w 54],hints 0x25fba574ae9c37ba774ee95d3cbf0d32fe42ba574aea8323aa754e95d54850bd21642ba774eeaa5fbaa754e9dd548597f215a4b498f91e5d2ba58f32fe3ccb774ee9e5bcbf8f71e5d3ba796f21642c79754eaa3cc8590b2ddd53aa⟩,
⟨41,5,[w 51,w 49,w 54,w 40],hints 0x692e943a3a569321e3cc7969321da4c7c692e963cba5692e9e5bba76932fe3cc796932fe5bc7b692e9e3cba70e72fdd2ba50e0e9e43ba70d6e9dd2ba70d52fe43cbf692eaa3cbaa6932165bc856932163cc85692eaa5bbaa0d1215d2ba50caeaa61baa0c0ea9d2baa0bf21661c850bb215d3ba70b8eaa5fbaa0b6ea9d3baa0af2165fc85⟩,
⟨42,3,[w 747,w 17,w 11,w 12],hints 0x7b711e383db7c713225be37c8f91f1c4b82711e0e41382af6e933e3⟩,
⟨42,3,[w 17,w 415,w 11,w 12],hints 0x20ac4782d05609c4787504dedbdb7c713225be3896f8df1c15896f8df1c13⟩,
⟨42,3,[w 17,w 11,w 12,w 797],hints 0x223c137b705609bdb7b71c20b3db7c704e25be37c712e25be37c8f91f1c0d⟩,
⟨42,3,[w 449,w 17,w 11,w 12],hints 0x7b711e383db7c713225be37c8f91f1c0d83904e0abdb826f6eafbe3⟩,
⟨42,4,[w 451,w 17,w 11,w 12],hints 0x1edc3a7b71c223c478e10ea0cbdb88ef6df1c477c712e0f44c89711e25be383cf8e25bdb7c8f8e06be47c6f6df1c4b81b03609c1e8261e623c470f107a0e41388f04c3bc0d82b04dedbdb827036098767b6f6da134289d04df1be3⟩,
⟨42,3,[w 452,w 17,w 11,w 12],hints 0x7af10e0cbd77c713225be37c8f91f1c0f82710e23c1382af5dedbdb826f8e273e3⟩,
⟨42,3,[w 290,w 17,w 65,w 12],hints 0x20ac4782d0562644c89707a25c1581f055edc478e0f6dedc15684f6df23e4⟩,
⟨42,4,[w 290,w 17,w 57,w 11,w 12],hints 0x103621c1981b04e21c478270560ac130f91322644b83d12e06c0f89704e274137e110df84437aef5c3dc1368504df1be3⟩,
⟨42,3,[w 17,w 57,w 11,w 522],hints 0x7af10e2abd782710e23c1382af5dedbdb7c713221be37c8f91f1c0f7c704ebf3e3⟩,
⟨42,3,[w 454,w 17,w 57,w 11],hints 0x85af5dedbdb7aef8df1c0f7c704e22be37af035ebc4382711e09c437c7131f1c4c⟩,
⟨42,4,[w 17,w 57,w 11,w 537,w 12],hints 0x110c3fc430fcf5e21c557af035ebc1388711e09b4282704da5c2d7aef6dedbe383d10df1c4b7c6f5df1c0f7c704e933e3⟩
]
def nb4 : Array Node := #[
⟨42,1,[w 191,w 129],hints 0x200400801⟩,
⟨42,2,[w 129,w 120,w 12],hints 0x1f2081866f91edc7088ef6e25be4⟩,
⟨42,3,[w 129,w 17,w 65,w 12],hints 0x82b11e0b4157c9079f33e47c9054413e47b71c223bdb85af6e25be4⟩,
⟨42,4,[w 129,w 17,w 57,w 11,w 12],hints 0x103621c1981b04e21c478270560ac13106f8e0f4437c6f91f1c0d7c704e9e3e3886fc221bf07aef5da5c1368504e25be3⟩,
⟨42,4,[w 422,w 17,w 57,w 11,w 12],hints 0xf5e21c557af04e21c478270b5ebbdb7b71322644b83cf91ebc4b89704e2741383d10e0f44381af5e09b428261d9f1be3⟩,
⟨42,1,[w 192,w 155],hints 0x200400801⟩,
⟨42,2,[w 155,w 121,w 11],hints 0x1f23e47c621a23bdb8e0f6e263e3⟩,
⟨42,3,[w 122,w 155,w 17,w 11],hints 0x7c8f91f1c0f886f5e383d7898f8e0abd77b6f6e09be310ef8e23c13⟩,
⟨42,4,[w 155,w 17,w 57,w 11,w 12],hints 0xf5e2ac197af04c4441c827055ebbdb7b6f8e0f3ee7c8f91f1c0f7c704e863e388710e2abd78aaf5da441368504e25be3⟩,
⟨42,4,[w 17,w 57,w 11,w 12,w 424],hints 0x107a21c0d7aef5e06bd7887155ebc130f2d0a09c1388711e09c157aef6dedbe37c710e25bee7af035ebc0d89704e27413⟩,
⟨42,3,[w 17,w 431,w 11,w 12],hints 0x7b711e0cbdb82711e0e41382af6e09bdb7c713225be37c8f91f1c0d7c704e273e3⟩,
⟨42,3,[w 263,w 122,w 17,w 11],hints 0x1ebc0d7af0360abd77b6f6e09c4c88b04debc0d7af035f1be388f04da1413⟩,
⟨42,4,[w 263,w 17,w 57,w 11,w 12],hints 0xf5e2ac197af04c4641c827055ebbdb7b713225c1e7af035ebc0d89704e2741388710debc0d7af03445c1368504df1be3⟩,
⟨42,3,[w 17,w 57,w 433,w 12],hints 0x7af10e0cbd782710e0b41382af5dedbdb7c7131f33e37c8f91f1c0f7c704ec63e3⟩,
⟨42,3,[w 548,w 17,w 57,w 12],hints 0x82710e23c137c713225be37c704e273e37af10e0cbd77af055edbdb7c8f91f1c0f⟩,
⟨42,4,[w 518,w 17,w 57,w 11,w 12],hints 0xf5e21c557af04e21c47827055ebbdb7b713221be37c8f91f1c0f7c704eafbe383d10c47bd711cf5da441368504e25be3⟩,
⟨42,2,[w 834,w 120,w 11],hints 0x1f23e47c75fa23bdb8e0f6e263e3⟩,
⟨42,2,[w 191,w 120,w 11],hints 0x1ed8817b7131edc707b711df1be3⟩,
⟨42,3,[w 120,w 11,w 12],hints 0x7b70e9edc7088f11e3843a8e0f6e23bdb7c711df1c4b12513225c47896f8c48be3896f6df23e3104f91f1bdb7c712e9344b⟩,
⟨42,2,[w 191,w 17,w 11],hints 0x7b6205edc0f7b7055edc477c6f8e23c13⟩,
⟨42,3,[w 17,w 120,w 11,w 12],hints 0x1edc478e0f6e0989488f04dedc157b6d0a23c1d88f0eded8827b703df1be3⟩,
⟨42,3,[w 65,w 120,w 11,w 12],hints 0x7b711e383db7c713225be37c8f91f1c4b87711e1d44781ef6e09be3⟩,
⟨42,3,[w 434,w 65,w 11,w 12],hints 0x7b711e383db82711e1c41382af6df1c4c896f8df23e47c712e933e3⟩,
⟨42,3,[w 17,w 11,w 12,w 412],hints 0x223c137b705609bdb7b71c20b3db7c704e25be37c712e25be37c8f91f1c4b⟩,
⟨42,2,[w 435,w 11,w 12],hints 0x7b711e383db7c713225be37c8f91f1c4b⟩,
⟨42,3,[w 436,w 17,w 11,w 12],hints 0x7b711e383db7c713225be37c8f91f1c4b83904e0abdb826f8c4cbe3⟩,
⟨42,4,[w 17,w 65,w 11,w 12],hints 0x1edbf07b71c223c478e0fc2383db88ef6e09c1e82626a23c4713107a0e41388f04da134282b04dedbdb7c711df1c4b83d13225c47896f8e0f3e3896f6df23e3106f91f1bdb7c712c3e44b7c61d9f189782704c4b095126f8e09be3⟩,
⟨42,2,[w 192,w 121,w 12],hints 0x22644c896219edc478e0f6df23e4⟩,
⟨42,2,[w 545,w 121,w 12],hints 0x1f258c866f91edc7088ef6e25be4⟩,
⟨42,3,[w 121,w 11,w 12],hints 0x7b70e9edc7088f11e3843a8e0f6e23bdb7c711df1c4babf13225c47896f8c43be3896f6df23e313af91f1bdb7c712c4e44b⟩,
⟨42,3,[w 122,w 121,w 11,w 12],hints 0x7af10e383d77c713225be37c8f91f1c4b88f11e07bd77b6f6e09be3⟩,
⟨42,2,[w 192,w 17,w 12],hints 0x899132258867b711e0b3db7c8f91edc15⟩
]
def nb5 : Array Node := #[
⟨42,3,[w 17,w 121,w 11,w 12],hints 0x1edc478e0f6e09b4288f04dedc157b628223c4588e21dedbd97b703df1be3⟩,
⟨42,3,[w 122,w 609,w 11,w 12],hints 0x7af10e383d77c713225be37c8f91f1c0f87104e0abd7826f5eafbe3⟩,
⟨42,3,[w 17,w 729,w 11,w 12],hints 0x20ac4782d05609c477e104dedbdb7c713225be3862f8df1c15896f8df1c13⟩,
⟨42,4,[w 122,w 17,w 11,w 12],hints 0x1ebbf07af1c221c438e0fc2383d7886f5df1c437c712c4644c89710e25be3110f8e25bd77c8f8e06be47c6f5df1c4b81b03da134288f04e21c131470360ac137aef5e09c0d7b6269ebbdb82628a098797c6f8c5089f13d04df1be3⟩,
⟨42,3,[w 57,w 11,w 830,w 12],hints 0x7c713225be37af10e0cbd77c8f91f1c0f82710e23c13826f8e273e382af5dedbdb⟩,
⟨42,3,[w 733,w 57,w 11,w 12],hints 0x7af10e0cbd782710e23c1382af5dedbdb7c713225be37c8f91f1c0f7c704e273e3⟩,
⟨42,4,[w 17,w 57,w 474,w 11,w 12],hints 0xf5e21c197e110e2abd782710e23c1382af5dedbdb826d21a14137c713225be37c8f91f1c0f7c629852be37c704e273e3⟩,
⟨42,3,[w 467,w 57,w 11,w 12],hints 0x81f1560cc0f826fc20e41382b05609c707c713225be37c8f91f1c0f7c704e273e3⟩,
⟨42,3,[w 620,w 57,w 11,w 12],hints 0x7c91320cbe482713223c13862f91edbe47c713225be381ef91f1be47c713a09be3⟩,
⟨42,4,[w 17,w 57,w 11,w 12,w 476],hints 0x110e21bd77aefc22ac1968504e09b4b826fc20e4138e504e09c70152f8df18a87c712e25be3896f8df1c4b7c704e273e3⟩,
⟨42,3,[w 321,w 133,w 17,w 57],hints 0x1f1c1389cf8e21c1388f04e263e3896f8debc157b6f6df23e47c703e0cbd7⟩,
⟨42,4,[w 321,w 17,w 57,w 11,w 12],hints 0x2ae2ac4382710e23c138e504e09c707c713225be3896f8df1c4b7c704e273e37e110debbd7826d0a0989a7c712df1c4b⟩,
⟨42,4,[w 133,w 17,w 57,w 11,w 12],hints 0x2adf83d7826fc20e41382af5dedbdb7c712e25be37c8f91f1c0f7c704e273e388710e2abd769104da1413896f8e25be3⟩,
⟨42,5,[w 17,w 57,w 11,w 12],hints 0x15af5df83d715915621c43155155f841914ef5e21bd768504e30c1368429221c43684d0a30c4768504e21c13684d0a06c1568504debbd768504e06bdb68426debbdb120f8e21be311b12e0f44c11512e21c4b112f8e0f3e310b12debbe4108f8e06be4100f8debbe30fb12e06c0f684f8c3d3e36851a609c136851a5a144e684f8e09be3⟩,
⟨43,3,[w 802,w 18,w 13,w 14],hints 0x7b7239cd3db7bd26249bde7c8f91ef493721239ccb9071ee4292b90⟩,
⟨43,3,[w 18,w 477,w 13,w 14],hints 0x1c7c8e72ee3dc848e810e41edb907bd26249bde926e3dc6b8f926e41ef390⟩,
⟨43,3,[w 18,w 13,w 14,w 738],hints 0x247390720e3dc83db70f2c5cbb877bce4249b907bd24e49bde7c8e1def387⟩,
⟨43,3,[w 718,w 18,w 13,w 14],hints 0x70f23a58b877bd26249bde7c8e1def387732e41c7b90720f6eaf390⟩,
⟨43,4,[w 478,w 18,w 13,w 14],hints 0x1c3b9a70f2c64748e962e69cc38791ce1def48e7bd249cd49892523a493de734f7a493db7c8f79c3b877bcf6def49270ee1dc839a7202ca4748e162e69ccb9091ce405838771ee41edb90720e1dc80af7b6f6da0b41926e41ef390⟩,
⟨43,1,[w 187,w 142],hints 0x200400801⟩,
⟨43,2,[w 142,w 118,w 14],hints 0x1c80b4800e41c6caf91ce3649b90⟩,
⟨43,2,[w 413,w 118,w 13],hints 0x1c7b907215f64738d95ee364c390⟩,
⟨43,2,[w 187,w 118,w 13],hints 0x1c68b471b261c6caf71b239c8390⟩,
⟨43,3,[w 118,w 13,w 14],hints 0x71b015c6caf91d23a57c0595ee364738d721239c849316f26249c8e926e405b390926e35c7b9016ae41c838d72124e92c93⟩,
⟨43,3,[w 64,w 118,w 13,w 14],hints 0x7b723a02bdb7bd26249bde7c8f91ef49380b23a02c8e71ae35c8390⟩,
⟨43,2,[w 187,w 18,w 13],hints 0x7b62d1c6b8d71ee41c848e720f7a47390⟩,
⟨43,3,[w 18,w 118,w 13,w 14],hints 0x1edc8e734f6dc80ba91ce41c7b90720d064739a91d015ed8b571ae35ef390⟩,
⟨43,3,[w 479,w 64,w 13,w 14],hints 0x7b723a02bdb72123a0239071ee41ef498926f79f23e47bd24e92b90⟩,
⟨43,3,[w 18,w 13,w 14,w 547],hints 0x247390720e3dc83db7b72c5cbbdb7bce4249b907bd24e49bde7c8f91ef493⟩,
⟨43,2,[w 828,w 13,w 14],hints 0x71b23a58b8d72126249b9071ee41c8493⟩,
⟨43,3,[w 423,w 18,w 13,w 14],hints 0x7b723a58bdb7bd26249bde7c8f91ef493732e41c7b90720f785f390⟩,
⟨43,3,[w 64,w 336,w 18,w 14],hints 0x24c498926e69edc8e962f6df23e4721239cbb9072124dc6b90720f6da0b90⟩
]
def nb6 : Array Node := #[
⟨43,3,[w 142,w 64,w 18,w 14],hints 0x7c8e69f43e4721239cbb90720f905ab907b6e6a473db926f91fbb90⟩,
⟨43,4,[w 64,w 18,w 13,w 14],hints 0x1edb9a7b72c64748e962e69cd3db91cf6def48e7bd24dcd49892723a49bde734f7a49bdb7c8f7860be47bcf6def49318124dc839a7202fe4748e17ae69ccb9091ce41a3b4771ee41edb907202f1c80af7bcf785d8b9170e41ef390⟩,
⟨43,1,[w 204,w 125],hints 0x200400801⟩,
⟨43,2,[w 204,w 119,w 14],hints 0x24c49892630dc6c8e962e35c8390⟩,
⟨43,2,[w 397,w 119,w 14],hints 0x1c858b800e41c6cb191ce3649b90⟩,
⟨43,2,[w 125,w 119,w 13],hints 0x1c7b9072030e4738d962e364c390⟩,
⟨43,3,[w 119,w 13,w 14],hints 0x71b021c6cb191d23a58c08962e364738d721239c8493abd26249c8e926e4063390926e35c7b9018ae41c838d72124c62493⟩,
⟨43,3,[w 124,w 119,w 13,w 14],hints 0x71b23658b8d7bd26249bde71af91c6c9391d239c6b8c71af6dc8390⟩,
⟨43,2,[w 204,w 18,w 14],hints 0x931262498c3721239cbb90720f91c6b90⟩,
⟨43,3,[w 18,w 119,w 13,w 14],hints 0x1c3c8e962e1dc834191ce41c7b907203264748a91c319edb8771ae35ef390⟩,
⟨43,3,[w 124,w 763,w 13,w 14],hints 0x71b23658b8d7bd26249bde7c8e35ef38d808e41c7b90720f6aaf390⟩,
⟨43,3,[w 18,w 481,w 13,w 14],hints 0x1c7c8e72ee3dc848e7e6e41edb907bd26249bde7f8e3dc6b8f926e41ef390⟩,
⟨43,3,[w 124,w 125,w 18,w 13],hints 0x7c8e1dc6b8d91ae1e58b87930f79c7b90720f6dc83de18ce4247390⟩,
⟨43,3,[w 124,w 326,w 18,w 13],hints 0x1ed3877b4e1ded3877b4e1def3de71ee41c83db72126245390721239a0b90⟩,
⟨43,4,[w 124,w 18,w 13,w 14],hints 0x1c3bf370f2c646c8d962fce58b8791ae1def48d7bd24c6749892723649bde19af7a49bda7c8f79c3b877bcf69c6c9370ee35a3b4791ce4246b90198e1dc7b907b4e41c83877202fded3db72032dc80b27bcf78650c818ee41ef390⟩,
⟨43,4,[w 56,w 336,w 18,w 13,w 14],hints 0xe1e46b9870f2624c492735249c3b8d7e7235f9c8d7b4e1def3de7212364739071ee41c80c072124a49b90720d05a3b90⟩,
⟨43,3,[w 56,w 18,w 13,w 511],hints 0x70f235cd3877bd26246bde7c8e1dc6b8d7212364739071ee41c83db720f7abeb90⟩,
⟨43,3,[w 801,w 56,w 18,w 13],hints 0x7b4f79c6b8d7eee41c83db720f7a49b9070ee1ded48d7bd261ef498721239c848d⟩,
⟨43,4,[w 56,w 18,w 13,w 495,w 14],hints 0x12346948d1a2f6a46b9a7b4e1dc3bde735235ef4927bcf69ef38d72123647390682e41c83617eee41c83db720f7a92b90⟩,
⟨43,4,[w 142,w 56,w 18,w 13,w 14],hints 0xe1e46b9870ef79cd48d7bcf91ef3877212364739071ee41c80c1720f7a9db9091ae6a46b9a7b4e1e493de682e41a3b90⟩,
⟨43,4,[w 789,w 56,w 18,w 13,w 14],hints 0xf6a46b9a7b52624c492734f91ed492721236473907eee41c83db72124a49b90735235cd48d70ee1def3de720d05c80af⟩,
⟨43,4,[w 56,w 125,w 18,w 13,w 14],hints 0xe1e4eb9870ef79cd3ee7c8e1dc6b8d91b2364eb8793ae1e493de720335ccb9071ee41c83db720f7a85b90720d05a3b90⟩,
⟨43,4,[w 56,w 18,w 13,w 14,w 473],hints 0xe6a46b877b4f69c3b8791b275c3bde7bd236493ee7b4e1ded3877202c9a0b907212364739071ee41c83db72124a49b90⟩,
⟨43,4,[w 326,w 56,w 18,w 13,w 14],hints 0xe1e4eb9870f2624939a7b4e1ded387720339ccb9071ee41c83db72124a49b9091b235ed3877b4e1def3de682e41a3b90⟩,
⟨43,3,[w 56,w 18,w 483,w 14],hints 0x70f235cc3877bce61f43de7c8e1dc6b8d721235cbb9071ee41c83db720f7ac5b90⟩,
⟨43,3,[w 56,w 484,w 18,w 14],hints 0x7bd262493de70f235cc38770ef91c6b8d72123647390720f7a49b9071ee41c83db⟩,
⟨43,4,[w 425,w 56,w 18,w 13,w 14],hints 0xe1e46c9d70f26246bde7c8e1dc6b8d7212364739071ee41c83db720f7aaf3907352346d3871b2e1e493de6b0e41a0b90⟩,
⟨43,3,[w 56,w 13,w 429,w 14],hints 0x7bd262493de70f235cc38770ef91c6b8d72123647390720f7a49b9071ee41c83db⟩,
⟨43,3,[w 417,w 56,w 13,w 14],hints 0x70f235cc3877212364739071ee41c83db7bd262493de7c8e1dc6b8d7bce4249b90⟩,
⟨43,4,[w 56,w 18,w 485,w 13,w 14],hints 0xe1e46b987352364eb877bd262493de7c8e1dc6b8d7bc3746e3de7212364739071ee41c83db720d61a3b90720f7a49b90⟩,
⟨43,3,[w 56,w 398,w 13,w 14],hints 0x71b275cc38d7bd262493de7c8e35ef38d720fcdccb9071ee41c84b1720f7a49b90⟩,
⟨43,3,[w 497,w 56,w 13,w 14],hints 0x7c9261cc3e4721262473907f8e41c83e47bd262493de71ae35ef3e472124dc83de⟩
]
def nb7 : Array Node := #[
⟨43,4,[w 56,w 18,w 13,w 14,w 486],hints 0x123646b8770ee6a4eb981c0f79ef0df7bd24a493de924f79ef49268ee41c8361720fcdccb90964e41c84b1720f7a49b90⟩,
⟨43,3,[w 261,w 123,w 56,w 18],hints 0x1c83de926e424c3de924f7a46b9091ce41c3be471ae35c838f720f6dcc387⟩,
⟨43,4,[w 261,w 56,w 18,w 13,w 14],hints 0x38a4ec8d7bd262493de924f79ef49272123647390964e41c84b1720f7a49b90735235c3b877bd249ef492720d1dc80bf⟩,
⟨43,4,[w 123,w 56,w 18,w 13,w 14],hints 0x389cd3877bd24a493de7c8e1dc6b8d720fcdccb9071ee41c83db720f7a49b9091b2364eb87924f7a493de6b0e41a3b90⟩,
⟨43,5,[w 56,w 18,w 13,w 14],hints 0x1c8e1dcd3871c727646c8d1c3275cd3981bce1e46b871b6f7a46bde1b1249cd4981af24a46c921acf79cd3de1ab249ed3e41a8f79c3b871a6f79ed38d1a1249c3b8d68ee425239068e33e46c8d68ed1e5248e68ee4246b9068ed1dc3b8f68ee41ed39068ee41c3b9068e309ed3db68ee425439068e2cdef3de682d0654493682e41ef390⟩,
⟨44,2,[w 309,w 86,w 34],hints 0x8d2f92353e47c8f89f24697af1aa723d7⟩,
⟨44,3,[w 86,w 331,w 34,w 32],hints 0x1f13e47c9374733d7804f5e34be48d4f5e723d79c8f92353e48bf1aa354e4⟩,
⟨44,3,[w 262,w 86,w 34,w 32],hints 0x7af375ebc698d4f5e723d78d31aa354e47af009ebcdd7c8f922fc6a⟩,
⟨44,2,[w 299,w 86,w 32],hints 0x8d4f5e723d77c4f91f24697c91a6353e4⟩,
⟨44,3,[w 86,w 34,w 197,w 32],hints 0x26ebd77c4f91f24697c83a6033e48d4f5e723d78d53927246a8d2f92353e4⟩,
⟨44,3,[w 205,w 86,w 34,w 32],hints 0x8d2f91f24698d53927246a8d2f92353e47aef5df24697c91a66d46a⟩,
⟨44,4,[w 86,w 34,w 32,w 44],hints 0x1ebc077af37475cdd9bb01e013d71d4f5df24077c91a4744698d301e34be41cef9234bd77c4f926ebe47c8f5df24699bb1a5a23448bf1aa03c6a8d5376354e47aef5e724dd9c91a9ebbd79c91a634c6a7c8f92354698d5391f23e4⟩,
⟨44,2,[w 307,w 141,w 44],hints 0x7c7195f43e38d11aa354077f8f8df23e4⟩,
⟨44,2,[w 52,w 141,w 257],hints 0x7c71a5f53e38d31aa354077f8f8df23e4⟩,
⟨44,3,[w 52,w 141,w 338,w 44],hints 0x232c698d23b9f1c657d4f8df13e38cb1aa354078d31aa350ed7f8f8df23e4⟩,
⟨44,4,[w 52,w 141,w 34,w 32,w 44],hints 0x136a2fcdd8bf17e34c699b51a66e8ef7e517df945f7acf59f1be38bf1aa354078d53927246a8d31aa354e48d53aa7546a⟩,
⟨44,3,[w 307,w 34,w 32,w 44],hints 0x7ad17df53d67c736a2fbe37c4f8df18ed8bf1aa354077eaf59ebbd77f8f8df23e4⟩,
⟨44,3,[w 52,w 34,w 32,w 257],hints 0x7ad17df53d67c71a62fbe37c4f8df18ee8bf1aa354077eaf59ebbd77f8f8df23e4⟩,
⟨44,3,[w 457,w 52,w 34,w 32],hints 0x7acf8df1c697eaf59ebbd77f8f8df23e47acfa9eb45f7c71a5f1c6980f1aa2fc6a⟩,
⟨44,4,[w 52,w 34,w 32,w 338,w 44],hints 0x117c79c5f1e4f5a2fbea7ad375eb3e39b517df1c697c6f59f18ef8bf1aa354076891aa350f17eaf59ebbd77f8f8df23e4⟩,
⟨44,4,[w 458,w 52,w 34,w 32,w 44],hints 0x136a2fcdd8bef8e6d45f7c6f89f1cdd8bf1aa354078d53927246a7f8f8df23e48bf36a2fcda7acf5a34be38d5392354e4⟩,
⟨44,4,[w 502,w 52,w 34,w 32,w 44],hints 0xf5a2fbea7ad17e34c699b4f89eb4698bf1aa354077eaf59ebbd78d31aa354e49b517e6d45f9baf59f1be39c91aa7246a⟩,
⟨44,3,[w 52,w 34,w 460,w 44],hints 0x7ad17df53d67c7195f53e37c4f8df1cdd9b4faa014027eaf59ebbd77f8f8df23e4⟩,
⟨44,3,[w 309,w 52,w 34,w 44],hints 0x7c71a634be38bf1aa350e67f8f8df23e47ad17df53d67c6f89f1c697acfd5ebbd7⟩,
⟨44,4,[w 52,w 331,w 34,w 32,w 44],hints 0xf5a6ecdd7acf8e6d3f17c4f8df1cdd8bf17c7c3d61eef5a34be39b51aa350e77eaf59ebbd77f8f8df23e49c91aa354e4⟩,
⟨44,3,[w 52,w 34,w 463,w 44],hints 0x7ad17df53d68cb1a634bf17c6f8deb4698bf1aa354077eaf59ebbd78d31aa354e4⟩,
⟨44,3,[w 441,w 52,w 34,w 44],hints 0x7c71a634be38bf1aa354077f8f8df23e47acfaa2fbd68d2f8deb3e37aef5dfabd6⟩,
⟨44,4,[w 52,w 34,w 32,w 44,w 464],hints 0x136a2f8fb7acf587d3d68befa9eb3e37c717e34bf17ad375eb4696891aa3534f8bf1aa354077eaf59ebbd78d31aa354e4⟩,
⟨44,4,[w 262,w 52,w 34,w 32,w 44],hints 0xf5a6ecdd7ad17634cda7ad375eb4699b51aa350e87eaf59ebbd78d31aa354e48bf17deb4dd7ad375f1be369f1a9a246a⟩,
⟨44,4,[w 265,w 52,w 34,w 32,w 44],hints 0xf5a2fbea7ad1762fbe37c4f8df1cdd8bf1aa354077eaf59ebbd77f8f8df23e49b517e6ebd69baf5a34be39c91aa7246a⟩,
⟨44,3,[w 52,w 32,w 744,w 44],hints 0x7c71a634be37ad17df53d67c6f89f1c698bf1aa354067f8f8df23e47eaf59ebbd7⟩,
⟨44,3,[w 299,w 52,w 32,w 44],hints 0x7ad17df53d68bf1aa350e97eaf59ebbd77c71a634be37c4f8df1c697c6ff1f23e4⟩
]
def nb8 : Array Node := #[
⟨44,4,[w 52,w 34,w 197,w 32,w 44],hints 0xf5a2fbea9b517e6ebd67c71a634be37c4f8df1c697c64007fbe38bf1aa350ea7eaf59ebbd78d53927246a7f8f8df23e4⟩,
⟨44,3,[w 52,w 520,w 32,w 44],hints 0x9b5375f53ea7c71a634be37c4f8df1c699b51aa354078d53927246a7f8f8df23e4⟩,
⟨44,3,[w 556,w 52,w 32,w 44],hints 0x7c517df53e28d11aa354077f6f89ebbe27c71a634be38d2f8df1be27c8f91fe3e3⟩,
⟨44,4,[w 52,w 34,w 32,w 44,w 727],hints 0x117e2fbd67ad36a6ebea206f8df19027c71a634be38d2f8df1c696891aa3534f9b51aa354078d53927246a7f8f8df23e4⟩,
⟨44,4,[w 205,w 52,w 34,w 32,w 44],hints 0x13526ec5f7c71a634be38d2f8df1c698bf1aa350eb8d53927246a7f8f8df23e49b517deb3d67c71a5f1c6969f1a9a246a⟩,
⟨44,4,[w 488,w 52,w 34,w 32,w 44],hints 0x13526d3d67c71a634be37c4f8df1c699b51aa354077eaf59ebbd77f8f8df23e48bf17e6ebd68d2f8e34be38d5392354e4⟩,
⟨44,5,[w 52,w 34,w 32,w 44],hints 0x20cf5a6d3d620b3762fc5f2093766d3ea202f5a2fbd61fcf8e2fbe31fb1a66d4691f91a62fc691f2f8e6d3e31ed1a5eb3e21eaf8e6ebe31e8f8deb3e31e11a66ec69688d122fc5f6891a9f946a6891aa2fc6a6883b1f94076891a9fabf5689391eb3d6689391fabd76891a9eb3d7689391fe3fc6891a9f1be36891a9fe3e4689391f1be4⟩,
⟨45,2,[w 358,w 70,w 53],hints 0x95af8655be17c8f91f0ca87b52ae713da⟩,
⟨45,3,[w 70,w 259,w 53,w 46],hints 0x1f23e47c3374843da86cf6a543e1956f6a713da9c4f8655be19472ae55ce2⟩,
⟨45,3,[w 325,w 70,w 53,w 46],hints 0x7b5375ed4a8956f6a713da95b2b655ce27b50d9ed4dd7c2f8651cab⟩,
⟨45,2,[w 286,w 70,w 46],hints 0x956f6a713da7c8f91f0ca87c32b655be1⟩,
⟨45,3,[w 70,w 53,w 201,w 46],hints 0x26ebda7c8f91f0ca87c242e1cbe1956f6a713da95738a714ab95af8655be1⟩,
⟨45,3,[w 165,w 70,w 53,w 46],hints 0x950f85f0ca8957392714ab95af8655be17b4f69f0ca87c32a26c4ab⟩,
⟨45,4,[w 70,w 53,w 46,w 39],hints 0x1ed43c7b537486cdd9bb0f21b3da218f69f0c3c7c32a0854a89510f2543e1212f86543da7c8f866ebe47c2f69f0ca89bb2a1a1b439472ae1e4ab95737655ce27b4f6a714dd9c52aded3da9c52a2544ab7c2f8655ca8957389f0be1⟩,
⟨45,2,[w 248,w 127,w 39],hints 0x7c9295f33e495b2b655c3c862f91f0be4⟩,
⟨45,2,[w 38,w 127,w 276],hints 0x7c92a1f63e495b2b655c3c862f91f0be4⟩,
⟨45,3,[w 38,w 127,w 237,w 39],hints 0x252ca8950441ef4a57d8f79f23e494b2ae55c3c9512ae5590f85ef79f0be1⟩,
⟨45,4,[w 38,w 127,w 53,w 46,w 39],hints 0x136251cdd94728e544a89b12a26e9117e928dfa4a37acf59ef3de9472ae55c3c95738a714ab9512ae55ce295741682cab⟩,
⟨45,3,[w 248,w 53,w 46,w 39],hints 0x7ad28df63d67bd36251bde7c8f91ef10f9472ae55c3c858f59ed3da85ef79f0be1⟩,
⟨45,3,[w 38,w 53,w 46,w 276],hints 0x7ad28df63d67bd2a251bde7c8f91ef1109472ae55c3c858f59ed3da85ef79f0be1⟩,
⟨45,3,[w 469,w 38,w 53,w 46],hints 0x7acf79ef4a8858f59ed3da85ef79f0be17acfb1eb4a37bd2a1ef4a88792ae51cab⟩,
⟨45,4,[w 38,w 53,w 46,w 237,w 39],hints 0x128c8aca3228f5a51bec7ad375eb3de9b128def4a87bcf59ef1119472ae55c3c6872ae55913858f59ed3da85ef79f0be1⟩,
⟨45,4,[w 471,w 38,w 53,w 46,w 39],hints 0x136251cdd946f7a6c4a37bcf91ef4dd9472ae55c3c95738a714ab85ef79f0be194736251cd87acf5a543de95738a55ce2⟩,
⟨45,4,[w 447,w 38,w 53,w 46,w 39],hints 0xf5a51bec7ad28e544a89b0f91eb4a89472ae55c3c858f59ed3da9512ae55ce29b128e6c4a39baf59ef3de9c52ae714ab⟩,
⟨45,3,[w 38,w 53,w 505,w 39],hints 0x7ad28df63d67bd295f63de7c8f91ef4dd9b0fb21b436858f59ed3da85ef79f0be1⟩,
⟨45,3,[w 358,w 38,w 53,w 39],hints 0x7bd2a2543de9472ae5590885ef79f0be17ad28df63d67c8f91ef4a87ad0b1ed3da⟩,
⟨45,4,[w 38,w 259,w 53,w 46,w 39],hints 0xf5a6ecdd7acf7a6c3ef7c8f91ef4dd94728c8d3d6232f5a543de9b12ae55909858f59ed3da85ef79f0be19c52ae55ce2⟩,
⟨45,3,[w 38,w 53,w 393,w 39],hints 0x7ad28df63d694b2a2543ef7c8f91eb4a89472ae55c3c858f59ed3da9512ae55ce2⟩,
⟨45,3,[w 536,w 38,w 53,w 39],hints 0x7c92a2543e49472ae55c3c862f91f0be47acfb251bd6950f91eb3e47b4f6a163d6⟩,
⟨45,4,[w 38,w 53,w 46,w 39,w 615],hints 0x13625191d7acf588e3d6946fb1eb3de7bd28e543ef7ad375eb4a86872ae55b519472ae55c3c858f59ed3da9512ae55ce2⟩,
⟨45,4,[w 325,w 38,w 53,w 46,w 39],hints 0xf5a6ecdd7ad27e544d87ad375eb4a89b12ae5590a858f59ed3da9512ae55ce294728deb4dd7ad375ef3de6a32ada1cab⟩,
⟨45,4,[w 369,w 38,w 53,w 46,w 39],hints 0xf5a51bec7ad27e51bde7c8f91ef4dd9472ae55c3c858f59ed3da85ef79f0be19b128e6ebd69baf5a543de9c52ae714ab⟩
]
def nb9 : Array Node := #[
⟨45,3,[w 38,w 46,w 586,w 39],hints 0x7bd2a2543de7ad28df63d67c8f91ef4a89472ae55c3985ef79f0be1858f59ed3da⟩,
⟨45,3,[w 286,w 38,w 46,w 39],hints 0x7ad28df63d69472ae5590b858f59ed3da7bd2a2543de7c8f91ef4a87bd0bdf0be1⟩,
⟨45,4,[w 38,w 53,w 201,w 46,w 39],hints 0xf5a51bec9b128e6ebd67bd2a2543de7c8f91ef4a87bc48890bde9472ae5590c858f59ed3da95738a714ab85ef79f0be1⟩,
⟨45,3,[w 38,w 731,w 46,w 39],hints 0x9b1375f63ec7bd2a2543de7c8f91ef4a89b12ae55c3c95738a714ab85ef79f0be1⟩,
⟨45,3,[w 576,w 38,w 46,w 39],hints 0x7c928df63e495b2b655c3c862f91ed3e47bd2a2543de950f91ef3e47c2f8617bde⟩,
⟨45,4,[w 38,w 53,w 46,w 39,w 432],hints 0x128e51bd67ad3626ebec24af79ef1247bd2a2543de950f79ef4a86872ae55b519b12ae55c3c95738a714ab85ef79f0be1⟩,
⟨45,4,[w 165,w 38,w 53,w 46,w 39],hints 0x134e6eca37bd2a2543de950f79ef4a89472ae5590d95738a714ab85ef79f0be19b128deb3d67bd2a1ef4a86a32ada1cab⟩,
⟨45,4,[w 575,w 38,w 53,w 46,w 39],hints 0x134e6c3d67bd2a2543de7c8f91ef4a89b12ae55c3c858f59ed3da85ef79f0be194728e6ebd6950f7a543de95738a55ce2⟩,
⟨45,5,[w 38,w 53,w 46,w 39],hints 0x250f5a6c3d624f37651ca324d3766c3ec246f5a51bd6240f7a51bde23f2a26c4a823d2a251ca8236f7a6c3de2312a1eb3e422ef7a6ebe422cf79eb3de2252a26eca8686d0e51ca36872adfa4ab6872ae51cab686439fa43c6872ae1642c687389eb3d668738a163da6872adeb3da68738a17c2f6872adef3de6872ae17be1687389ef3e1⟩,
⟨46,2,[w 135,w 365,w 30],hints 0x90721642bce7551f9da3aa754f15cf3aa⟩,
⟨46,2,[w 135,w 47,w 366],hints 0x90b21242bce755215dabaa754f15cf3aa⟩,
⟨46,3,[w 135,w 47,w 320,w 30],hints 0x23f48590a4ae3f484908f3a42c8490a4a9d547e76aea9d4baa754f15cf3aa⟩,
⟨46,4,[w 135,w 48,w 47,w 50,w 30],hints 0xef23c3bc8f11e24248479d2127e4fc9091e242c859e32167b12c90921642cfc7791e1de478738e7280484a01211d53aa⟩,
⟨46,3,[w 48,w 365,w 50,w 30],hints 0x7391e1dab9c8f1212423ce77ce71cf39e7553c63c3aa752ea9d512a754f15d5baa⟩,
⟨46,3,[w 48,w 47,w 50,w 366],hints 0x7391e1dab9c8f1212423ce77ce71cf39e7552163c3aa752ea9d512b754f15d5baa⟩,
⟨46,3,[w 570,w 48,w 47,w 50],hints 0x77ce71cf39e738ea9d5485754f15d5baa738ed5ce47879d2123c484755215d5485⟩,
⟨46,4,[w 48,w 47,w 50,w 320,w 30],hints 0x11e09847825ee723c3b57393d9ce478909211e7345909210973be738e79cf3aa9e31e1d5485754e71d512c754f15d5baa⟩,
⟨46,4,[w 569,w 48,w 47,w 50,w 30],hints 0xef23c3bc8f11e24248479d2127e4fc908eaa78c78754ea5d54f6754f15d5baa8f0ef23c3bc738e72424fc9093f242baa⟩,
⟨46,4,[w 558,w 48,w 47,w 50,w 30],hints 0xe723c3b57391e24248479cef9ce39e73d1e242c859e2ea5ce48590921642cfc9e31e278c789ece727e4849f9211d53aa⟩,
⟨46,3,[w 48,w 47,w 574,w 30],hints 0x7391e1dab9c9e2ed5e63cc77ce71cf39e7551f9dabaa752ea9d54f6754f15d5baa⟩,
⟨46,2,[w 302,w 48,w 71],hints 0x75521642baa73d2127e39e754ea5d5485⟩,
⟨46,3,[w 302,w 48,w 47,w 30],hints 0x8f12124213575521642baa754f15d5baa7391e1dab9c738ef9cf39e754ea5d5485⟩,
⟨46,3,[w 301,w 48,w 71,w 50],hints 0x24239e912e79d4baa7553d9d54fc908ea89ab9e798e7a42478908f3a42baa⟩,
⟨46,4,[w 301,w 48,w 47,w 50,w 30],hints 0xe727b4f67393c64248426eef9ce39e73ceaa78bbb752ea9d54f6754f15d5baa8f11e09b39c268e72424fc9093f242baa⟩,
⟨46,3,[w 48,w 47,w 597,w 30],hints 0x7391e1dab9c8f1212423ce77ce71cf39e8fd21642bbb754ea9ce48590921642cfd⟩,
⟨46,3,[w 806,w 48,w 47,w 30],hints 0x8f1212423ce75521642baa754f15cebaa738ed63c39c73ce79df39c90aea9ce3aa⟩,
⟨46,4,[w 48,w 47,w 50,w 30,w 567],hints 0x13c63c13a738e709cb9c8f0ed5ce345909211a8478909211e73be738e79cf3aa7551e242bbb7393d9ce48590921642cfd⟩,
⟨46,3,[w 277,w 48,w 71,w 50],hints 0x908e7a44b9e73d3d9cf48590921642cfd73cf31cf4f68f1211d53aa⟩,
⟨46,4,[w 277,w 48,w 47,w 50,w 30],hints 0xe727b4f67393c642484278ef9ce39e73d1de42cf17393d9ce48590921642cfd8f11e1ce4f67393d9a848468b211d53aa⟩,
⟨46,4,[w 152,w 48,w 47,w 50,w 30],hints 0xe723c3b57391e24248479cef9ce39e73d1de3c3aa752ea9d54f6754f15d5baa9e31e27b39c9ece727e4849f921242baa⟩,
⟨46,2,[w 218,w 71,w 50],hints 0x908e7a7eb9e752ea9d548575521642baa⟩,
⟨46,3,[w 48,w 71,w 188,w 50],hints 0x27b39e908e7a7e39e908f3a7e484752ea9d54857544fde6baa75521642baa⟩
]
def nb10 : Array Node := #[
⟨46,3,[w 300,w 48,w 71,w 50],hints 0x9093f244c8490aea9d548575521642baa73ce7a78c84755215d5485⟩,
⟨46,4,[w 48,w 71,w 50,w 30],hints 0x1cf3ce73d3d8a0cf69ecf39e639e280e79a2b458f1211e74849093da424fc73ce7a7e4f6913211cf39e754f39d548527921642bce90aea89bbaa90ae79d4baa9ecea9d539e7552167b485755211d54859f921642c8490aeaa7e3aa⟩,
⟨46,3,[w 47,w 50,w 566,w 30],hints 0x75521642baa7391e1dab9c754ea5d54858f1212423cd78aea9d5baa77ce71cf39e⟩,
⟨46,3,[w 218,w 47,w 50,w 30],hints 0x7391e1dab9c8f12124213f77ce71cf39e75521642baa752ea9d5485754f15d5baa⟩,
⟨46,4,[w 48,w 47,w 188,w 50,w 30],hints 0xe723c3b57791e27b39c8f12124214077ce71cf39e9093f27e48475521642baa752ea9d5485754510a1baa754f15d5baa⟩,
⟨46,3,[w 565,w 47,w 50,w 30],hints 0x7793d9dabb59e3212423ce9093f244c8475521642baa752ea9d5485754f15d5baa⟩,
⟨46,3,[w 564,w 47,w 50,w 30],hints 0x7531e1daba9907212423ce786ea5cf3a975521642baa90aea9d53a9754eade2baa⟩,
⟨46,4,[w 48,w 47,w 50,w 30,w 563],hints 0x11e23c39c738ef27b3b568b212423509e3212423ce9093f244c8428eea9d514675521642baa90aea9d5485754f15d5baa⟩,
⟨46,4,[w 300,w 48,w 47,w 50,w 30],hints 0x13b27b4788f1212421419093f244c8475521642baa90aea9d5485754f15d5baa7791e1ce39c6a1211a2c84755215d5485⟩,
⟨46,4,[w 562,w 48,w 47,w 50,w 30],hints 0x13b1de39c9e3212423ce77ce71cf39e75521642baa752ea9d5485754f15d5baa8f11e27b39c9093f2424fc90aeaa42baa⟩,
⟨46,5,[w 48,w 47,w 50,w 30],hints 0x294e71de39c2933da3c4782913d9de3b528ae723c39c68ad163c47868b211de48468b2123c48468a509de3ce68b211df3be68b3f1ce39c68b3f1df39e68b211ce39e27ceaa3c3aa27b21678c852772163c485270eaa78baa267215ce3a9264eaa7b3aa262ea9ce3aa25b2167b48568aeaa423aa68af167e3c568af16423ab68aeaa7e3aa⟩,
⟨47,2,[w 273,w 157,w 37],hints 0x7c9181f4be47b71aa34bdb8d2f91edbe4⟩,
⟨47,2,[w 157,w 294,w 55],hints 0x8d4f6e323db7c8f91f1cca7c71aa30be3⟩,
⟨47,3,[w 157,w 334,w 55,w 37],hints 0x1edc608c8f6e3546a8d2535ed94c7b71a5f1c608c2f8dedbe37c7329ee3e3⟩,
⟨47,4,[w 157,w 42,w 43,w 55,w 37],hints 0xf6e2e4627b72b62e4a88b8f6e383db9511aa35469944f6e58bdb8d31a65414e98b17262c5c7b71c1edc707bcf79f1be3⟩,
⟨47,3,[w 42,w 43,w 713,w 37],hints 0x7b7172313db7bd17230bde7b6f79ef4a87c71aa34be37b6f8df1c697bcf8df1c69⟩,
⟨47,3,[w 273,w 42,w 43,w 37],hints 0x7bd17230bde7c728a2e3e37c8f91f194c7b718a2e3db950f79edbde8d2f8dedbe3⟩,
⟨47,3,[w 42,w 43,w 294,w 55],hints 0x8b8f6e313db7b6f79ef4ca7bd17230bde7b6f8df1ccc7c71aa2e3e37bcf8df194d⟩,
⟨47,4,[w 42,w 43,w 334,w 55,w 37],hints 0xf6e2e4627b7171a545c2a4f6ca8bdb2a0f7a2e4617bcf6def3de9952a1ef3e3945171f1bdb7c6f8e664697c6f79f194e⟩,
⟨47,4,[w 807,w 42,w 43,w 55,w 37],hints 0xf6e2e4627b72b62e4a88b8f6e383db950f8e5145c7c6f6df1be3998f71f1ca88b928a2e4a28e0f6e383db7bcf7a34be3⟩,
⟨47,4,[w 561,w 42,w 43,w 55,w 37],hints 0xf6e2e4627b6f7a2e4617bcf6def3de9951aa35469944f6e58bdb8d2f71ef4699451725145c962f6e58bdb950f79f1be3⟩,
⟨47,3,[w 95,w 292,w 42,w 43],hints 0x7bd2a1ef4697bcf6def4a87c6f8e2e3de8c2f7a3546a8d329a313db⟩,
⟨47,4,[w 292,w 42,w 43,w 55,w 37],hints 0x55a2e4a68b8f7a2e4617bd2a1ef3de9511aa354699491a658c6e7bd2a1ef46969b171a545c7b6f6def4a87bd2a1f1be3⟩,
⟨47,4,[w 42,w 43,w 55,w 560,w 37],hints 0x11725145c944f6e2e4627b72c5edbde8b9185ef4a87bcf7a543db7bcf7a543e3945171f1c697c6f6df1c6e7bcf8df1ca8⟩,
⟨47,3,[w 42,w 559,w 55,w 37],hints 0x7b7186533db7bd2b630bde7b6f79ef4a87c718230be37b6f8df1ccc7bcf8df1ca8⟩,
⟨47,2,[w 95,w 42,w 247],hints 0x7c8f91f1c698c4f7a543de8d4f8e34be3⟩,
⟨47,3,[w 42,w 247,w 55,w 37],hints 0x2b5186314627bd186543de7b6f79ef4a87c71aa34be37b2f8df1c697bcf8df1c69⟩,
⟨47,3,[w 318,w 95,w 42,w 43],hints 0x1f23e47c72a22e3de8c2f7a533e38b8f8cad3de7b6f7a34be37b718a2e3db⟩,
⟨47,4,[w 318,w 42,w 43,w 55,w 37],hints 0x5722e4a68b8f7a2e4617bd2a1ef3de950f8e5145c7c6f65f1cb17bcf8df1ca88b928a2e4a27b6f6cadbde2b2f7a34be3⟩,
⟨47,3,[w 42,w 543,w 55,w 37],hints 0x7b7172313db7bd17230bde7b6f79ef4a87c71aa34be37b6f8df1c697bcf8df1c69⟩,
⟨47,3,[w 594,w 42,w 55,w 37],hints 0x7b7172313db8d51aa34ca47b6f65edc697bd17230bde7b6f79ef4a87c6f8def469⟩,
⟨47,4,[w 593,w 42,w 43,w 55,w 37],hints 0xf6e2e4627b6f7a2e4617bcf6def3de9511aa35469948f65edc697bd2a1ef46969b171a545c962f6cafbde2bcf79f1be3⟩
]
def nb11 : Array Node := #[
⟨47,3,[w 95,w 42,w 288,w 43],hints 0x7bcf7a34be37c71a5edbe37c71a6314ad8c318a533db8d4f8e34be3⟩,
⟨47,4,[w 42,w 288,w 43,w 55,w 37],hints 0x5862e4628c52b62e4618c32a2384ae69b171a545c7b6f6def3de7c71aa34be38d2f8df1c698d2f8df1c698d2f8df1c69⟩,
⟨47,4,[w 42,w 43,w 55,w 591,w 37],hints 0x128a2e4a28b8f6e2e4a67b71c1edbde8b9289ef4a87bcf6def4ae7c71aa34be38d2f8df1c697b6f8df1c697bcf8df1c69⟩,
⟨47,3,[w 590,w 43,w 55,w 37],hints 0x7b7172313db7bd17230bde7b6f79ef4ca7c71aa34be37b6f8df1c697bcf8df1c69⟩,
⟨47,2,[w 95,w 284,w 43],hints 0x7c8f91f1c698c4f7a543de8d4f8e34be3⟩,
⟨47,3,[w 284,w 43,w 55,w 37],hints 0x2cb172314627bd172543de7a8f79ef4a87c71aa34be37b6f8df1c697bcf8df1c69⟩,
⟨47,3,[w 367,w 95,w 42,w 43],hints 0x1f23e47c71a6313de944f7a353e38d2f8e543de2caf8dedbe37b718a513db⟩,
⟨47,4,[w 367,w 42,w 43,w 55,w 37],hints 0x59e2e4628c4f7a2e4a27bcf51ef4707c71aa34be38d2f8df1c697bcf8df1c699451725145c7b6f6e543de2ccf8cb23e3⟩,
⟨47,3,[w 759,w 43,w 55,w 37],hints 0x7b7172313db7bd17230bde7b6f79ef4a87c71aa34be37b6f8df1c697bcf8df1c69⟩,
⟨47,3,[w 499,w 43,w 55,w 37],hints 0x7b7172533db95b17230c617b6f51edca87c71aa34be37b6f8df1c697bcf8df1c69⟩,
⟨47,4,[w 453,w 42,w 43,w 55,w 37],hints 0xf6e2e4a67b72b62e4618c2f51edca87c71aa34be37b6f8df1c698d2f8df1c6969b171a545c8e0f6def3de2d4f8cb4be3⟩,
⟨47,4,[w 95,w 42,w 43,w 55],hints 0x2543db7b6f78b3bde7bcf6def4a82c32a234bdb7b6f8cae3e37c6f6df1c692ad1a634bde7bcf8e543e37c6f79f1c699511a5a534a8c5171edbdb8b92a22e4a27bcf7a514a88c3171ef3de9451a63545c7c6f8e2e4698d3289f1be3⟩,
⟨47,5,[w 42,w 43,w 55,w 37],hints 0x694f6cb63db6951c22e45c6951c1a5462694f6e2e3db694f7a513de6952a22e45c6952a251461694f7a2e3de2d72a1edbdb2d0f7a383de2c6f79edbde2c52a2384a8694f8e2e3e36951a65146a6951a62e469694f8e513e32c11a5edbdb2baf8e58be32b0f8dedbe32af1a658c692ab1a5ef3de2a8f8e543e32a6f8def3e329f1a654469⟩,
⟨48,2,[w 150,w 339,w 31],hints 0x9813025fc2a7552edd83aa755091d1baa⟩,
⟨48,2,[w 150,w 33,w 283],hints 0x9813025fc2a7552fdd9baa755091d1baa⟩,
⟨48,3,[w 150,w 33,w 364,w 31],hints 0x25dcbf97e5be5dcbe97d0aa5fcbe97e5b9d3cbb766e9dd53aa74f08dd1ba7⟩,
⟨48,4,[w 150,w 36,w 33,w 41,w 31],hints 0xeea5b3ba96d2da5f4be8552fa7ccf997d2da5fcbf9e72fe7b17097d2fe5fcf97752d9dd4b6738e72844bea112f9d3ba7⟩,
⟨48,3,[w 36,w 339,w 41,w 31],hints 0x7392d9d9b9c96d2fa5f42a83ee71d1ba374f3ce5b3a7754ea9d396e74f08dd6ba7⟩,
⟨48,3,[w 36,w 33,w 41,w 283],hints 0x7392d9d9b9c96d2fa5f42a83ee71d1ba374f2fe5b3a7754ea9d396f74f08dd6ba7⟩,
⟨48,3,[w 777,w 36,w 33,w 41],hints 0x83ee71d1ba3738e9dd3cbf74f08dd6ba7738ecdce4b68552fa5b4be74f2fdd3cbf⟩,
⟨48,4,[w 36,w 33,w 41,w 364,w 31],hints 0x12d8ba4b62e6e725b3b37393d9ce4b697d2fa1534697d2f8b941f738e8dd1ba79e72d9d3cbf74ee71d397074f08dd6ba7⟩,
⟨48,4,[w 589,w 36,w 33,w 41,w 31],hints 0xeea5b3ba96d2da5f4be8552fa7ccf997ce9e79cb674eea9d3cf674f08dd6ba796ceea5b3ba738e725f4f997d3e65fba7⟩,
⟨48,4,[w 749,w 36,w 33,w 41,w 31],hints 0xe725b3b37392da5f4be85507dce3a37472da5fcbf9e6ea9ce4bf97d2fe5fcf99e72da79cb69ece727ccbe9f32f9d3ba7⟩,
⟨48,3,[w 36,w 33,w 588,w 31],hints 0x7392d9d9b9c9e6ece13c2783ee71d1ba374f2edd9ba7754ea9d3cf674f08dd6ba7⟩,
⟨48,2,[w 346,w 36,w 72],hints 0x74f3025fba77472fa7cba3754ea9d3cbf⟩,
⟨48,3,[w 346,w 36,w 33,w 31],hints 0x96d2fa5f17974f2fe5fba774f08dd6ba77392d9d9b9c73907dd1ba3754ea9d3cbf⟩,
⟨48,3,[w 281,w 36,w 72,w 41],hints 0x25f3a3988e8dd53aa74f3d9d3cf997ce9cbcba384ee8e5f4b697d0aa5fba7⟩,
⟨48,4,[w 281,w 36,w 33,w 41,w 31],hints 0xe727b4f67393ce5f4be2f707dce3a3746e9e79bb8754ea9d3cf674f08dd6ba796d2d8bd39c2f0e725f4f997d3e65fba7⟩,
⟨48,3,[w 36,w 33,w 587,w 31],hints 0x7392d9d9b9c96d2fa5f42a83ee71d1ba39772fe5fbb8754ea9ce4bf97d2fe5fcfb⟩,
⟨48,3,[w 752,w 36,w 33,w 31],hints 0x96d2fa5f42a7552fe5fbaa755091cfbaa738ece5b39c746e8e0fb9c97eea9ce3aa⟩,
⟨48,4,[w 36,w 33,w 41,w 31,w 420],hints 0x13ce5b17e738e70beb9c96cecdce34697d2f9a74b697d2fa1541f738e8dd1ba774f2da5fbb87393d9ce4bf97d2fe5fcfb⟩,
⟨48,3,[w 280,w 36,w 72,w 41],hints 0x97ce8e623a37473d9d1cbf9813025fcfb74709dd1cf696d2f9d3ba7⟩
]
def nb12 : Array Node := #[
⟨48,4,[w 280,w 36,w 33,w 41,w 31],hints 0xe727b4f67393ce5f4be30107dce3a37472d25fcf37393d9ce4bf97d2fe5fcfb96d2d9ce4f67393d9a74be68d2f9d3ba7⟩,
⟨48,4,[w 279,w 36,w 33,w 41,w 31],hints 0xe725b3b37392da5f4be85507dce3a37472d25b3a7754ea9d3cf674f08dd6ba79e72da7b39c9ece727ccbe9f32fa5fba7⟩,
⟨48,2,[w 315,w 72,w 41],hints 0x97ce8e7dba3754ea9d3cbf74f3025fba7⟩,
⟨48,3,[w 36,w 72,w 193,w 41],hints 0x27b3a397ce8e7cba397d0aa7ccbe754ea9d3cbf74e60e14ba774f3025fba7⟩,
⟨48,3,[w 252,w 36,w 72,w 41],hints 0x97d3f6624be97ee9dd3cbf74f3025fba7746e8e79cbe74f2fdd3cbf⟩,
⟨48,4,[w 36,w 72,w 41,w 31],hints 0x1d1c2a7473d8c2cf69ed0aa13ba3308e8da334696d2fa154be97d3da5f4f9746e8e7ccf69892f9d1ba374f0a9d3cbf3012fe5fc2a97ee9cbdba797ee8dd53a79ecea9d3ba374f2fe7b4bf74f2f9d3cbf9f32fe5fcbe97ee9e7cba7⟩,
⟨48,3,[w 33,w 41,w 809,w 31],hints 0x74f2fe5fba77392d9d9b9c754ea9d3cbf96d2fa5f429846e9dd6ba783ee71d1ba3⟩,
⟨48,3,[w 315,w 33,w 41,w 31],hints 0x7392d9d9b9c96d2fa5f18383ee71d1ba374f2fe5fba7754ea9d3cbf74f08dd6ba7⟩,
⟨48,4,[w 36,w 33,w 193,w 41,w 31],hints 0xe725b3b37752da7b39c96d2fa5f18483ee71d1ba397d3e67ccbe74f2fe5fba7754ea9d3cbf74e620c3ba774f08dd6ba7⟩,
⟨48,3,[w 585,w 33,w 41,w 31],hints 0x7753d9d9bb39e72fa5f42a97d3e6624be74f2fe5fba7754ea9d3cbf74f08dd6ba7⟩,
⟨48,3,[w 602,w 33,w 41,w 31],hints 0x7552d9d9baa9813025f42a848ea9d1baa74f2fe5fba797eea9d3baa74eeb611ba7⟩,
⟨48,4,[w 36,w 33,w 41,w 31,w 758],hints 0x12da5b39c738eea7b3b368d2fa5f34e9e72fa5f42a97d3e6624be316e9dd398a74f2fe5fba797ee9dd3cbf74f08dd6ba7⟩,
⟨48,4,[w 252,w 36,w 33,w 41,w 31],hints 0x13b67b4b696d2fa5f18597d3e6624be74f2fe5fba797ee9dd3cbf74f08dd6ba77752d9ce39c69d2f9a34be74f2fdd3cbf⟩,
⟨48,4,[w 584,w 36,w 33,w 41,w 31],hints 0x13b5dd39c9e72fa5f42a83ee71d1ba374f2fe5fba7754ea9d3cbf74f08dd6ba796d2da7b39c97d3e65f4f997ee9e5fba7⟩,
⟨48,5,[w 36,w 33,w 41,w 31],hints 0x31ce71dd39c31b3da5b4b63193d9dd3b3312e725b39c68cd1a5b4b668d2f9dd4be68d2fa5b4be68c619dd42a68d2fa0fc1f68d3e5ce39c68d3e60fba368d2f9ce3a3304e9e5b3a73032fe79cbf2ff2fe5b4bf2f8e9e79ba72ef2fdce3aa2ece9e7b3aa2eae9dce3a72e32fe7b4bf68ce9e5f3a768d08e7cc2368d08e5f3ad68ce9e7cba7⟩,
⟨49,4,[w 186,w 74,w 82,w 81,w 85],hints 0x12026ec879012fe7b4dd97f302404bf9012167b4dd90b21242c859792165fb549bb3da6ecf698d202634809c52fe72485⟩,
⟨49,4,[w 74,w 82,w 583,w 81,w 85],hints 0x12026ec879013767b4dd9ed2027bc809ef376714e29ed2f2404829052fe5fcdd9c93927b4809792025ec8590b38a72354⟩,
⟨49,4,[w 369,w 74,w 82,w 81,w 85],hints 0x12f26ecc39792fe714e297f302604bf9c52167b4dd90b21242cbc90b2fe714859bb3da6ecf6901202714bf9c52fe72485⟩,
⟨49,4,[w 72,w 74,w 82,w 81,w 85],hints 0x12026ec879012fe714e297f31a40482905376724e49ed212404e49c52fe724bf9ed3767b4dd9792025fce297f38a42c85⟩,
⟨49,4,[w 166,w 74,w 82,w 81,w 85],hints 0x12027ecc39012fe714e297f302404829052167b35f90921642cbd90b2fe714859bb3767fc809ff202714bf9c52fe72485⟩,
⟨49,4,[w 74,w 82,w 81,w 85,w 582],hints 0x13da6ecbc9012025e4809bb21e404bf9c538a5fcbf9c538a5fcc090120a4148590b3767235f9012f2404bc9c52fe724bf⟩,
⟨49,4,[w 265,w 74,w 82,w 81,w 85],hints 0x12026ec879012fe7b4dd97f3025fc8090b3927248590921642ce490b2fe724859bb3da6ecf6979202714bf9c921672485⟩,
⟨49,4,[w 71,w 74,w 82,w 81,w 85],hints 0x12f26ecc3979376714e29ed3025e4e290b3927248598d21642cbd90b392724859ed3767b4dd9012025fcbf90b39242ce4⟩,
⟨49,4,[w 74,w 185,w 82,w 81,w 85],hints 0x12027ec879012fe7b35a981202414829bb37683c80a0f202714bf90b3927248590921642cbd90b2fe7248590b39272485⟩,
⟨49,4,[w 74,w 82,w 81,w 85,w 581],hints 0x13da6ec809792f2404809bb30e404bf97f3767135a9792025e48090b3927248590b3927248590921642cbd90b39272485⟩,
⟨49,4,[w 96,w 74,w 82,w 81,w 85],hints 0x13f67bcdd97f38a714bf9c52fe5fce290b392724859c921642ce490b2fe724859ed3764048097f38a5fce290b39242ce4⟩,
⟨49,4,[w 195,w 74,w 82,w 81,w 85],hints 0x13f67b48097f38a714bf9812024148290b3927248590921642cbd90b2fe724859bb3767bc809c52fe714bf9c921672485⟩,
⟨49,5,[w 74,w 82,w 81,w 85],hints 0x3372027b4803353de6ecdd6933de7b4876932026ec806b52fe6ecbf6b538a7b4e233338a6ece23312fe7b4bf32f38a5e4c032d2fe404806a52fe5e4826a538a404826bf2166ec856bf3927b4e432b3926ece43292167b485327392404843252165e4856af216404856af3925e4bd6a9216714856a93925fcbf323392714e43212165fc85⟩,
⟨50,4,[w 279,w 88,w 78,w 76,w 77],hints 0x12a26ecf99512aa724e19552b656caa9c31a66ecf68d31a6544f98d31aa34caa9ed3767b4dd9f32a27cca88cf19e7e469⟩,
⟨50,4,[w 70,w 88,w 78,w 76,w 77],hints 0x12a26ecf995119e74c708cf19e63c6d8cf3da6ecfc9bb3e6544fc9511aa33cfc9bb3da6ecf69513e6544f995519e34c69⟩,
⟨50,4,[w 190,w 88,w 78,w 76,w 77],hints 0x12a26ecf695119e724708cf19e56caa8cf1a66ecf68d31a6543548d51aa34caa9ed3767b4dd9f32a263c6798f19e7e469⟩,
⟨50,4,[w 88,w 78,w 76,w 414,w 77],hints 0x13da6ecf69bb3da6ecf99bb2a2544679c91c233ce18cf19e70c679551b633cf69bb3f26ec698d33e67e3548cf2aa33cac⟩
]
def nb13 : Array Node := #[
⟨50,4,[w 184,w 88,w 78,w 76,w 77],hints 0x12a26ecf995119e724e18cf19e56c6d8cf1a66eb5c8d32a27cc698d51aa34cac9ed3767cca89f32a274c679d319e7e469⟩,
⟨50,4,[w 88,w 78,w 76,w 77,w 493],hints 0x13766eca89f33e6544a89f33e6544aa8cf19e554679c31c233c6795b1b633c698d33da7e35c9f32a27e4a88cf2aa33caa⟩,
⟨50,4,[w 86,w 88,w 78,w 76,w 77],hints 0x13da6ecf99bb2aa7b4dd9552b6554f98d33767e4698d33f27e46998f1a634cac9bb3da6ecf69512a233c678d33f234cfc⟩,
⟨50,4,[w 152,w 88,w 78,w 76,w 77],hints 0x12a26ecf695119e724708cf2b6544678d33767e4698d32a27e4698d51aa34ce39ed3767b4dd9f32a2554679f91a67e469⟩,
⟨50,4,[w 95,w 88,w 78,w 76,w 77],hints 0x12a27ccf995139270cf69513e6544e18d33f27e4698d32a27e4699d31a634ce39bb376544f99513e633c678d33f234cfc⟩,
⟨50,4,[w 189,w 88,w 78,w 76,w 77],hints 0x12a26ecf99513926ec678cf2b636c678d33767e4698d32a27e4698d51aa34cac9ed3767cca89f32a270c679f91a67e469⟩,
⟨50,4,[w 88,w 78,w 202,w 76,w 77],hints 0x12a26eb609ed3767cca88cf392384678cf2b636c678cf412824678d33767e4698d32a27e4698d33f27e4698d51aa34cac⟩,
⟨50,4,[w 88,w 78,w 76,w 77,w 440],hints 0x13766eca89513da7cb608cf2aa554678cf38670c678cf2aa554678d33f27e4698d33f27e4698d33f27e4698d51aa34cac⟩,
⟨50,5,[w 88,w 78,w 76,w 77],hints 0x6c12a27b4a86c13e66ecdd3513e67b4f934f2a26eca834d19e6ec6734b3867b4e46953866ec7069519e7b46734919e544673472aa7ccad6a72aa5446d6a719e7cc676b91a67b4696b93f26ecdd3453f27b4fc3431a66ec696a91a67cc696a93f2544a83413f27ccfc33f1a65446933d3f233c6a33b1a65546a6ad1a633c696ad3f2554ac⟩,
⟨51,4,[w 427,w 73,w 87,w 79,w 83],hints 0xf79d93e77bcea9f6bae754ea9ef3ac754fb5d93ca794f7a543de8d2f1634baa7daec9f6bb27bd2a1ef4a8784ea9f1be3⟩,
⟨51,4,[w 160,w 73,w 87,w 79,w 83],hints 0xf79d93e77bcf0a33bc9784f09ef46d784f8dd93eb7c6f91f23e3950f15e13e3764fb5d93ed950f7a543de754eaa34be3⟩,
⟨51,4,[w 179,w 73,w 87,w 79,w 83],hints 0xfb5d942684ceaa33bae754eaa123ac754fb5d93ca7951a65435578aea9d43aa7daec9f6bb27bcf7a63baa98eea9f1be3⟩,
⟨51,4,[w 73,w 87,w 79,w 741,w 83],hints 0xfb5d93ed764f79d93e77bd2a1ef3aa8ceeb9d53aa784f09d53aa7bd089d53e3764fadf1c697c6f79f1b55784ea9e13aa⟩,
⟨51,4,[w 580,w 73,w 87,w 79,w 83],hints 0xf79d94267bceaa33bae754ea9ef3ac754d7634bb27bd2a1ef469784ea9e13aa7daec9ef4a87bd2a1e13aa784ea9f1be3⟩,
⟨51,4,[w 200,w 73,w 87,w 79,w 83],hints 0xf7a543e77bceaa33bc9754ea9ef3ac754d75f6be37c8f91f1ca878aea9d43aa764eca543de950f7a553aa954eaa34be3⟩,
⟨51,4,[w 781,w 73,w 87,w 79,w 83],hints 0xf79d93e77bd089f6bb2845092113de7c6ec9e53e37c8f91f1c697c708a34be3764fb5d93ed950f79d53aa8d2f8e34be3⟩,
⟨51,4,[w 173,w 73,w 87,w 79,w 83],hints 0xfb5d942684ceaa33bae755092543aa7c6ec9e53e38d2f8df1c6978aea9d43aa7daec9f6bb27bcf7a113aa7c71a5f1c69⟩,
⟨51,4,[w 73,w 95,w 87,w 79,w 83],hints 0xf7a543e77bcea9f6bae754f79d63aa764eca543de950f7a33baa7c71a634be37c8f91f1c6978aea9d43aa7c71a634be3⟩,
⟨51,4,[w 73,w 87,w 79,w 83,w 578],hints 0xfb5d93de9512a1ef3de765099ef3aa754eca33bae8cef7a36bde7c71a634be37c6ec9e53e37c8f91f1c697c71a634be3⟩,
⟨51,4,[w 623,w 73,w 87,w 79,w 83],hints 0xd66543b275519dd73aa75508a113aa7c6ec9e53e38d2f8df1c6978aea9d43aa7daec9ef3de844eaa113aa7c71a5f1c69⟩,
⟨51,4,[w 175,w 73,w 87,w 79,w 83],hints 0xd65f6bde75519e33baa754f79d63aa7c71a634be37c8f91f1c6978aea9d43aa764eca543de8ceeaa33baa8d2f8e34be3⟩,
⟨51,5,[w 73,w 87,w 79,w 83],hints 0x36af79f6bde3692a1d93b26b32a1f6be76b2f79d93de69aea9d93aa69b19df6c6736719dd93ae364ea9f6baa362eaa543aa361089ef3de6c908a543ac6c8ea9ef3aa35ef8df6be335d1a5d93b26bb1a5f6bca6baf8dd93e36ab1a5ef3e46aaf8e543e435af8def3e33591a654469356f8de13c53551a5d53aa6c51a5e13a86c4f8dd53aa⟩,
⟨52,4,[w 178,w 89,w 80,w 84,w 90],hints 0xf91d93e57c8ec9f6bb286f0c5f23e07c8ec9f6bb2806ff1f23dd7c92165fb55764fb5d93ed98cf92633e474ee9dd53aa⟩,
⟨52,4,[w 89,w 80,w 508,w 84,w 90],hints 0xf91d93e57c8ec9f6bb27dafe1f23f87c8e9df6baf74ee9df242e74f2fdd3baa7daec5d53aa7c8fe1d5485754e9dd5355⟩,
⟨52,4,[w 686,w 89,w 80,w 84,w 90],hints 0xf91d93e57c8e9df6baf74ee9df23e074eec9f6bb2806ff242be474f2fdd3c85764fb5d93ed7f0f91d3cbf74f2fdd53aa⟩,
⟨52,4,[w 177,w 89,w 80,w 84,w 90],hints 0xfe1d93ff7f0e9df6baf74ee9dfc48274eea9f6bb1754ff1fc3aa752ea9d54bf7daec9f6bb27c8f925fba797ee9e42baa⟩,
⟨52,4,[w 685,w 89,w 80,w 84,w 90],hints 0xf92403e57c8e9df6c3774ee9df23e074ed7a42bed7f0f91fc3e474f2fdd3c85764ec9fc3e47f0f91d3cbf74f2fdd53aa⟩,
⟨52,4,[w 169,w 89,w 80,w 84,w 90],hints 0xf91d93ff7c8e9e5fbaf74ee9df23e074ed79d93aa754f91eebaa752ea9d54bf7daeca5e3e4978f925fba797ee9e42baa⟩,
⟨52,4,[w 456,w 89,w 80,w 84,w 90],hints 0xf91d93e57c8ec9f6bb286f0c65fbe4754fb5d8baa754f91eebaa90aea9d5485764fb5d93ed85cf91d3ba7755215d5485⟩,
⟨52,4,[w 194,w 89,w 80,w 84,w 90],hints 0x10b9d943485ce9df6baf74f0c6173a7754fb5d8baa7550ba42baa752ea9d54857daec9f6bb27c8f925fba790aeaa42baa⟩,
⟨52,4,[w 684,w 89,w 80,w 84,w 90],hints 0xf92403e57c8d6e5fbed85cf92173e4754fb601baa754f91eebaa90aea9d5485764eca173e485cf91d3ba7755215d5485⟩,
⟨52,4,[w 159,w 89,w 80,w 84,w 90],hints 0xf91d94347c8d6dd93a774ef91f03a7755215d8baa754f91eebaa752ea9d54857daeca403e4900f925fba790aeaa42baa⟩
]
def nb14 : Array Node := #[
⟨52,4,[w 89,w 80,w 96,w 84,w 90],hints 0xf91d93e57daeca403e474f2fdd7ba774ef91f03a774f2fe5fba7755215d8baa754f91eebaa75521642baa752ea9d5485⟩,
⟨52,4,[w 89,w 80,w 84,w 90,w 627],hints 0xec9d93e47c8fb6403e574f2fe5fba774efb61bba774f202413a775521642baa754fb601baa75521642baa752ea9d5485⟩,
⟨52,5,[w 89,w 80,w 84,w 90],hints 0x698f91f6be4699201d93b2385201f6be5382f91d93e4380e9dd93a737f2fdf6bed6b72fdd93af6b6e9df6ba737ce9e173a737b2fdf23e46c72fe173e06c6e9df23a7378ea9d93aa377215f6bed6bd215d93b16bcea9f6baa374ea9fc3aa373215f23e46cb215fc3dd6caea9f23aa6ab215d3ba96aaeaa5fbaa370ea9d3baa36f2165fc85⟩,
⟨53,3,[w 139,w 144,w 132,w 683],hints 0x26ec5293114a36c6d92b3424d49589924e2844c89934668c4c8991aa2744c⟩,
⟨53,3,[w 162,w 139,w 144,w 132],hints 0x24ace49c5256264d28a91322646a89d132684528a526236c6d9271322844c⟩,
⟨53,4,[w 139,w 144,w 207,w 132],hints 0x8a53da291c59bb374e24f69a114a6ec5292b3764ace29ed392714dd9c52567b4959c524e4c4958a514a4ac938db38a2946d8993da264d19bb34a68cf68a91326ec4c89914a264fc92724e7e4528a113249c4c8992fe2646992b1aa34cbf89d1324ac4c⟩,
⟨54,3,[w 158,w 131,w 156,w 682],hints 0x27b44e92f13a4144e92533e4dc9289925e26c4c89934a6944c8992162944c⟩,
⟨54,3,[w 123,w 158,w 131,w 156],hints 0x2494fd9f524a264d28ab132264858a513267c4e89d25e4144e92f13226c4c⟩,
⟨54,4,[w 158,w 170,w 131,w 156],hints 0x9253da494f99bb3767ccf693924a6ec9289d376271c89ed3d8e3cdd99f13a7b44e89d24a274979f325e4bc9290513a7cc4e899376264d29ed34a694dd8ab1327b44c8992a22648592521642ca88a51324944c89913a264e492f25e7244e89b1324bc4c⟩,
⟨55,3,[w 193,w 105,w 104,w 154],hints 0x254cde9f32a6564e49c52b256cad95938a7b4de9cb2a67eca99fb2b271cac⟩,
⟨55,3,[w 201,w 105,w 104,w 154],hints 0x254cfc9892a6564e29c52b256cad95938a6f4de9cb2a67eca99c72b2714ac⟩,
⟨55,4,[w 31,w 105,w 104,w 154],hints 0x9513da544f99bb3767ccf69892a26eca895737655ce29ed392714dd9c52ae7b4ab9c52a256cab9f32b655ca895738a7cce23973da7b4e59bb37672cf69bc72a6ecde9cb2fa5f4fd9512a27ecbe953396544a99fb2fe5fce59572ae72cbf9593f655cac⟩,
⟨56,3,[w 101,w 100,w 188,w 126],hints 0x27b4e08d33827e4698d339e75c698d53927246a8d53ee7346a8d31aa354e4⟩,
⟨56,3,[w 197,w 101,w 100,w 126],hints 0x234cfc9131a6354e49c91aa34c6a8d5392704e09d71a67dc699c91aa7246a⟩,
⟨56,4,[w 101,w 100,w 30,w 126],hints 0x39d3da7b4e79bb37673cf69c07366ece08d33da34cfc9bb3767e4f69131a66ec698d33ee34c849cf212424fb8d91a673c698d5376354e49ed392724dd9c91aa7b46a8d539e354859f721642ce78db1aa7dc6a9c91a634c6a9f91aa354698d53927e4e4⟩,
⟨57,3,[w 149,w 153,w 162,w 98],hints 0x1f6c197552560b3aa75514a36baa721131f339072124e28390720eaa27390⟩,
⟨57,3,[w 133,w 149,w 153,w 98],hints 0x1d53ed834ea9c844b896e41c83aa89ce420cc198daeaa49baa896e4225b90⟩,
⟨57,4,[w 149,w 153,w 164,w 98],hints 0x3a2fb5f6c52764eca293ed832741d9419754ec9d54957dafb64abb275eea9f6baa75524dd54138a505609c93758eaa293aa720fb5c844b76513225bed72ae41d9390721149c83e3926f91f1c52726e4249b907212fdc8469754eaa34cbf89ce41d5390⟩,
⟨58,3,[w 151,w 123,w 137,w 103],hints 0x1f249282ef91d944e89cf92413e4721131d8390720f922939072125e26b90⟩,
⟨58,3,[w 268,w 151,w 137,w 103],hints 0x1f23b2830f91c844c898e41c83e48a4e420dc4e89cf924bbe4898e4226390⟩,
⟨58,4,[w 151,w 182,w 137,w 103],hints 0x7c8fb5f2492764eca493ed7cef91d93e43a8ec9d944e7db13a273b289c74df6c1b89d0460a4977c8f924bc117c1139f23e4720ec9c844c7db132263b272ce41f6b907212a1c84857c8f9242ca88a4e41f2390721139c83aa92eea9d544e722e424bb90⟩,
⟨59,3,[w 143,w 148,w 106,w 721],hints 0x1d93ad7c2eb5e3bc77c71a5f43e3754f85d63aa754faa013aa754f15d5baa⟩,
⟨59,3,[w 205,w 143,w 148,w 106],hints 0x1f1bb2794f8dd546a762ea9d53c5756ea9f53ad75af85e3bc77c2ea9d63aa⟩,
⟨59,4,[w 143,w 148,w 183,w 106],hints 0x75afb5d69d7764ec8eb3ed7d4eb5d93ad7c6fb5f1c69764eca34bed794f8dd93e38d2f85f0be375aeb5f1be178f1a5d6bc7754ec9d546a7db1aa353b2762ea9f6baa754eb5d54857c2f8642bad758ea9f0baa754ff1d53c57c6f15e2bfc756ea9f1baa⟩,
⟨60,3,[w 140,w 130,w 117,w 681],hints 0x1d93ab7c8eadf23ab7bd2a5f33de754f91d43aa754fb21b3aa754f79d6baa⟩,
⟨60,3,[w 165,w 140,w 130,w 117],hints 0x1ef3b284cf79d54ac75eea9d53de75aea9f63ab756f91f23ab7c8ea9d43aa⟩,
⟨60,4,[w 161,w 140,w 130,w 117],hints 0x7bcfb5ef4a8764eca543ed7cef79d93de754ec9d54ab7dafb655bb275eea9f6baa7550bdd54237bcf7a11c2f75aea9ef3aa756fb5d59da764ec8ecbed7d8eadd93ab756f79d5be4950f91f23de7c8eae543ab7c92fdf23ab754ea9d5cbf750f91d53aa⟩,
⟨61,3,[w 102,w 75,w 772,w 97],hints 0x245c4c881131c344c764e19c83909171322144c8a513a4bc4e7b0e19c538a⟩,
⟨61,3,[w 840,w 102,w 75,w 97],hints 0x1c844c836e4245c4c885131f2390710e4245c4c881131c339089d14a4bc4e⟩,
⟨61,2,[w 328,w 352,w 75],hints 0x89ce4267b90898e426eb908992622744c⟩,
⟨61,3,[w 352,w 102,w 75,w 97],hints 0x1c844c836e40ef44c889131f2390714e4245c4c89ce4267b9089d14a4bc4e⟩,
⟨61,2,[w 272,w 278,w 75],hints 0x8a4e4268390898e427b3908992622944c⟩
]
def nb15 : Array Node := #[
⟨61,3,[w 272,w 102,w 75,w 97],hints 0x1c848b764e424c4528a4781f2390714e422644c89ce427b39089d25e2944e⟩,
⟨61,3,[w 99,w 75,w 680,w 97],hints 0x245c4c885131c444c7dae21c83909171322044c89d14a4bc4e744e21c538a⟩,
⟨61,3,[w 679,w 99,w 75,w 97],hints 0x1c844c832e4245c4c881131d539070ce4245c4c885131c43908a513a4bc4e⟩,
⟨61,3,[w 99,w 278,w 75,w 97],hints 0x1c844c832e4245c4c8a4e42683903c11322244c754e41c539089d14a4bc4e⟩,
⟨61,3,[w 328,w 99,w 75,w 97],hints 0x1c848b7dae424c44e89c779d5390714e422644c8a4e426eb9089d25e27452⟩,
⟨61,3,[w 99,w 102,w 75,w 669],hints 0x1c83909171322144c833065f6bb29171322044c89d06dd944e89d14a4bc4e⟩,
⟨61,3,[w 677,w 99,w 102,w 75],hints 0x1f2390710e41d539070ce422745292f139d939089922e2144c89922e2044c⟩,
⟨61,4,[w 99,w 102,w 75,w 97],hints 0x72079dc84dd8991326e9e6764e42263903cb22e45c528991322948b8847922644c8a4f59f21e3720e40f13d6711149c83903c322e45c4e8991322748b88077e2644c89ce71d51dd720e40ee39c70d139c839089d24e274978a514a4bc9392f13a2944e⟩,
⟨62,5,[w 39,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925256714e292b24a4ac959c53da6ecfc9bb2fa494949292fe4ac9792f1326945589913242c528991323544f89912a264fc9bb3da6ecf695124a5449295725655c9589712e7244c⟩,
⟨62,5,[w 31,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925256714e292b24a4ac959c512e68c5489712e4245189712e34c4e897376724e49ed2a2494939272ae4ac9692d12a25ce49ed3767b4dd97d24a5f49297f2565fc959f912e2644c⟩,
⟨62,5,[w 592,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925256714e292b24a4ac959c512e68c5489712e4248489712e34c4e8972167b4dd90b20642c9290b2564b48589721625cfd9bb3da6ecf695124a714959c525625c848972122644c⟩,
⟨62,5,[w 207,w 29,w 27,w 24,w 26,w 19],hints 0x12a26ecf6951256714e292b2a24ac959c512e68c5489712e4245189712e34c4e897132694558992065444c8991aa27c4c897132264e49ed3767b4dd92524a4acab92b2ae7e44b9f912e42c4c⟩,
⟨62,4,[w 29,w 27,w 24,w 579,w 19],hints 0x9253764e49292b38a57c959252564acfb89734643c4b89721228c4b8971a62744b8993422ac4c8992162944c8991aa27c4c897132264fd⟩,
⟨62,5,[w 676,w 29,w 27,w 24,w 26,w 19],hints 0x124a7cc9c925256714e292b24a4ac959c512e68cd189712e4245189712e34c4e8971327b4558992162944c8991aa27c4c897132264fc9bb375b94923db24a714959c525668c4b9a312e6944c⟩,
⟨62,4,[w 29,w 675,w 24,w 26,w 19],hints 0x92937661c9492f38a7149792925e4bce28973462a44b89721228c4b8971a62744b9bd34a2ac5595325249c9495925e4b49789913225ce4⟩,
⟨62,5,[w 29,w 27,w 24,w 26,w 19,w 513],hints 0x13da6ec929512a2494929bb3e6494959572ae4ac959c538a4ac9292b2567137489712cf7c4b9a315225c4b90914625c4b8d313a25c4c8993766945595124a5449295725655c9589734a25ce4⟩,
⟨62,5,[w 181,w 29,w 27,w 24,w 26,w 19],hints 0x124a7cc9c925256714e292b24a4ac959c512e68cd189712e4245189712e34c4e89733a694f695124a5449295725655c9589734a25ce49bb3765449295124a55c9595725625cd18973462644c⟩,
⟨62,5,[w 672,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ecf9925256714e292b24a4ac959c512e68c5489712e4245189712e34c4e89733a6ec4c8992162944c8991aa27c4c897132264fc9ed3767cc929f324a81495a052567e44b9f912e6944c⟩,
⟨62,5,[w 671,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925256714e292b24a4ac959c51a66ecf68d31a6494948d319a34c9589934a2ac4c8992162944c8991aa3544c8d3132264e49ed3767b4dd9f324a7cc9297f25625c4b8991aa2646a⟩,
⟨62,5,[w 170,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c9252fe7b4dd97f24a5fc929f712e68c5489712e4245189719a5fc4b89934a2ac4c8992162944c8991aa27c4c897132264e49bb3da6ecf69252fa494be92b25634c4b9c91327244c⟩,
⟨62,4,[w 29,w 27,w 791,w 26,w 19],hints 0x9253766149292b38a714959252564ace289733e2a44b89721228c4b8971a62744b89934a3844c8992162944c8991aa27c4c897132264e4⟩,
⟨62,5,[w 29,w 577,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925256714e292b24a4ac959c512e6ec5489721228c4b8971a62744b9ed3767cc929f3249b9c953eb25668c4b89934a6944c8992162944c8991aa27c4c897132264e489934a6944c⟩,
⟨62,4,[w 825,w 27,w 24,w 26,w 19],hints 0x9273e65849392d38a7149692725a4b4e29ed3462a45497d24e4a49497f25a4bc9789934a2ac4c8992162944c8991aa27c4c897132264e4⟩,
⟨62,5,[w 29,w 27,w 24,w 26,w 19,w 761],hints 0x13766ec9297d2fa494929f33124949597f2fe4ac959c538a4ac9292b2567144b8973da68c5497d24a5f49297f2565fc956e9132261f789934a2ac4c8992162944c8991aa27c4c9a3132264e4⟩,
⟨62,5,[w 196,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925256714e292b24a4ac959c533668cdd97d24a5f49297f2565fc9589934a6944c8992162944c8991aa27c4c9a3132264e49ed3765f49297d24a5fc9597f25625c4b89934a264d2⟩,
⟨62,5,[w 708,w 29,w 27,w 24,w 26,w 19],hints 0x124a7ccc4925256714e292b24a4ac959c53367b44b89721228c4b8971a62744b89934a2ac4c8992162944c8991aa27c4c897132264e49bb37680c92a0324a714959c525668c4b9c91327244c⟩,
⟨62,5,[w 44,w 29,w 27,w 24,w 26,w 19],hints 0x13da6ecf99bb2567b4dd92b2464acf98973462a44b89721228c4b8971a634c4b89934a2ac4c8992162944c8991aa3544c897132264e49bb3da6ecf692524a714958d312e34c4b8d51323544c⟩,
⟨62,5,[w 30,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c925376714e29ed246494e28973462a44b8972124244b8971a62744b89934a2ac4c89921642c4c8991aa27c4c897132264e49ed3767b4dd9f324a4ac9590912e4244b90b13242c4c⟩,
⟨62,4,[w 29,w 24,w 489,w 26,w 19],hints 0x9253e661c928973462a44b89721228c4b92b3da4ec959252564acfb8d312e2744b89934a2ac4c8992162944c897132264fd8991aa27c4c⟩,
⟨62,5,[w 29,w 27,w 767,w 24,w 26,w 19],hints 0x124a7ccf99252567b49d9252564acf99bb37680c92a0324a714958973462a44b89721228c4b8971a62744b896dccfec4b89934a2ac4c8992162944c8991aa27c4c8993927244c897132264e4⟩,
⟨62,4,[w 29,w 27,w 24,w 613,w 19],hints 0x9253764e4929c138a7149d92b256494e289734643c4b89724a4a44b8971a62744b89934a4444c89924a49c4c8991aa27c4c897132264e4⟩,
⟨62,5,[w 29,w 27,w 24,w 26,w 19,w 670],hints 0x13da6eb75925248ffc929bb2724949592b3767149d9253e6494e28971a634c4b89734668c4b89721228c4b8971a634c4b8991aa3544c89934a6944c8992162944c8991aa3544c897132264e4⟩
]
def nb16 : Array Node := #[
⟨62,5,[w 163,w 29,w 27,w 24,w 26,w 19],hints 0x124a7ccf992536e714f69253e6494e28973462a44b89721228c4b8971a634c4b89934a2ac4c8992162944c8991aa3544c897132264e49bb376494f99253e64ac958d312e34c4b8d51323544c⟩,
⟨62,5,[w 779,w 29,w 27,w 24,w 26,w 19],hints 0x124a6ec9c92536e6ec959252564acf989734668c4b89721228c4b8971a62744b89934a6944c8992162944c8991aa27c4c897132264e49ed3767cc929f324a714959a312e68c4b9a51326944c⟩,
⟨62,4,[w 27,w 24,w 26,w 628,w 19],hints 0x89934a2ac4c9253764e49290b1322944c92b38a714958d513227c4c9252564ace28973462a44b89912e264e489721228c4b8971a62744b⟩,
⟨62,5,[w 29,w 27,w 24,w 678,w 26,w 19],hints 0x124a6ec9c9ed3767cc9292b38a714959252564ace292b40a814958973462a44b89721228c4b8973f27e44b8971a62744b89934a2ac4c8992162944c898dc901c4c8991aa27c4c897132264e4⟩,
⟨62,4,[w 29,w 27,w 740,w 26,w 19],hints 0x9ed3e64e49c92b38a714959252564ace289734637c4b8972123644b8972564bc4b89934a3844c89921636c4c8992564b44c897132264e4⟩,
⟨62,5,[w 29,w 27,w 24,w 26,w 19,w 704],hints 0x13766ec929253da7cc9c6eb2564aa0592b38a714959c52564ace28972124244b89734668c4b8972124244b8971a62744b89921642c4c89934a6944c89921642c4c8991aa27c4c897132264e4⟩,
⟨62,5,[w 167,w 29,w 27,w 24,w 26,w 19],hints 0x13d27ccdd92b38a714959c52564ace28973462a44b8972124244b8971a62744b89934a2ac4c89921642c4c8991aa27c4c897132264e49ed3764949292b38a4ace290912e4244b90b13242c4c⟩,
⟨62,5,[w 703,w 29,w 27,w 24,w 26,w 19],hints 0x13d27b49292b38a714959252564ace289734668c4b89721228c4b8971a62744b89934a6944c8992162944c8991aa27c4c897132264e49bb3767cc929c5256714959a312e68c4b9a51326944c⟩,
⟨62,6,[w 29,w 27,w 24,w 26,w 19],hints 0x41124a7b49240f3e66ecdd40d3e67b49c40924a6ec924052566ec9540338a7b4e240138a6ece23fd2567b4953f938a494923f72567cc956eb256494956eb38a7cce23f512e7b44b3f33466ecd13f13467b4543ed12e6ec4b6dd12e5f44b6dd212494846dd2125f4516dd12e4944b3e912e5fc4b3e71a64ac696e71a65fc4e6e712e4ac4b3e51326ec4c3e334a7b4d23e134a6ec553dd1327b44c3d91325444c3d7216494856e5216544526e51324944c6df13255c4c6df1aa4ac6a6df1aa55c4f6df1324ac4c3d539225c4b3d31327e44c6e913225c4c6e93927e4e4⟩,
⟨63,5,[w 735,w 21,w 9,w 8,w 16,w 45],hints 0xe72513b2738f7a544a87bcf59ce3a374728a5fca2a26e71eb39c7b50bdef3e17c2f92514b77c8f59ce3e4738f79f23e49510c25fbe49452de514b7738f59ce3d6950f7a543de74ee9dd5bab⟩,
⟨63,5,[w 674,w 21,w 9,w 8,w 16,w 45],hints 0xe72513b273928a544a8a30f59ce3a3746e9e55cab74eea9d53a77b4e9e11bad74eeae514b7756f59ce39d73aeae5442197ee9dd43a896f28a5bca27ace71eb39c7bcf7a5fba797ee9df23ab⟩,
⟨63,4,[w 93,w 542,w 8,w 16,w 45],hints 0x73b28dd939d7c32a654be1840e75d23a474f2b2563a7754ea9d3cac74f08dd6ba775128e71ba87b4ea1d44a97c2ea1f23a8⟩,
⟨63,4,[w 710,w 93,w 8,w 16,w 45],hints 0x73b28dd939d7c32a654be1840e75d23a47c928e1e3e47ace75f0be47c92a5d3cac958e9dd53aa74f2b1d3be175ae9dd43a8⟩,
⟨63,4,[w 92,w 93,w 9,w 8,w 45],hints 0x1ef4a9952f79d3cac958e9dd3bde75ae9deb4a37d8f59f1be37bd2a5eb3a77b4e9dceca3764e75cebde748e91d53aa74f2b1d5b9d⟩,
⟨63,3,[w 93,w 134,w 105,w 8],hints 0x95af7a563de754f79d23aa7552b1d93aa756f91f23ab7572b26c3ab7c8ea9d43aa⟩,
⟨63,4,[w 93,w 134,w 9,w 8,w 45],hints 0x1ef4a9952f7a53cac95883e17bde85ef79ceca3764e75cebde748e91d53aa75728df63ab756f91f23ab7c8eadd5be47c8e75d5b9d⟩,
⟨63,4,[w 329,w 93,w 9,w 8,w 45],hints 0x7bd2a654bde755391d7baa754f79d03aa75728df63ab756f91f23ab7c8ea9d43aa73aeca51b9d748e921039d958eaa1639d⟩,
⟨63,4,[w 93,w 105,w 9,w 8,w 16],hints 0x840e75d23a4754ea9d3a0f74ef79d6ba7946e75d939d952f7a54bde958e9deb39d756f91f23ab7c8e9dd43a875728e6c3ab⟩,
⟨63,2,[w 93,w 305,w 8],hints 0x754f79d23aa756f91f23ab7c8ea9d43aa⟩,
⟨63,3,[w 93,w 9,w 8,w 319],hints 0x21039d748e91d53aa74e84dd3bde75ae9deb39d756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 93,w 9,w 104,w 8,w 16],hints 0x840e75d23a4946e750a39d952f79d53aa74f2b1d3bde75ae9dd3cac958e9deb39d756f91f23ab75728dfa3ab7c8e9dd43a8⟩,
⟨63,4,[w 117,w 93,w 9,w 8,w 16],hints 0x21039d748e91d53aa74f2b1d3bde75ae9deb39d756f91f23ab7c8e9dd43a8764e7654bde952f7a563a7958e9db6bab⟩,
⟨63,5,[w 93,w 9,w 8,w 16,w 45],hints 0x1cea1673b37a51ca39bd451d939d946e75ef4a37bd2a68a4a995328e54bde42af7a54c20840f79ceb9d7bd081d24a973ae91d3ca374f2b28a4ac95928e563a7424e9e5639d754e9d08baa74ee75d3cac4212b1d3c2f74f08def3de8470bdd6ba77bce9dd5d5175739651ca39cb4766c3ab946eae8da0e7aceadceb9d756f79d5be4952f91f23de7c8eae54bab7c8835f23ab74ee9dd5a0c750f91d3ba8⟩,
⟨63,5,[w 93,w 21,w 9,w 8,w 16,w 45],hints 0xe72513b2738f7a544a87bd07dce3a3746e9e55cab74eea9d53a7956e9def3ad74f2de514a3946839ce39d7bd2a1ef4a997ee9e563a76d528a99ca27ace71ef4a87bd2a1ab3a7686e9dd5bab⟩,
⟨63,5,[w 21,w 9,w 8,w 16,w 455,w 45],hints 0x12de514b7944f5a513ed7ace71ce3de9512a1ef4a87bcf7a543d67bcf7a543a79572add3cab74ee9e55c2c74ee9ded3a77bceb5d3bab9452ddd5d1b756f59d5b9d756f91f23ab7c8e9dd43a8⟩,
⟨63,5,[w 702,w 21,w 9,w 8,w 16,w 45],hints 0xe72513b2738f7a544a87bd07dce3a3746e9e55cab74eea9d53a7956e9def3ad74eeae514b7756f55d5b9c756f91f23ab7c8e9dd43a896f28a5bca27ace725f3de97cf7a5fba797ee9ea8bab⟩,
⟨63,4,[w 92,w 9,w 701,w 16,w 45],hints 0x7ad28df63d67bd2a654bde7c6f8def4a974f2b2563a7858e9dd3bda85ee9dd3be17c928e7ebe4748e91d5bab74f2b1d3be4⟩,
⟨63,4,[w 92,w 700,w 9,w 16,w 45],hints 0x7ad28df63d674f2b2563a7858e9dd3bda7bd2a654bde7c6f8def4a97bce9df0ba775728e72bab73ae75d43a874f2b1f23ab⟩,
⟨63,2,[w 92,w 9,w 260],hints 0x74ef8dd6ba7748f91f23a4754ea9d3be4⟩,
⟨63,3,[w 92,w 9,w 8,w 348],hints 0x1f1be37bc876163a774ef69d3bde75ae9dceb9d756f91f23ab750ea1d3be4⟩,
⟨63,4,[w 92,w 105,w 9,w 8,w 16],hints 0x7c6f8def4a9858e9dd3bda74ef79d6ba7946f590f3d6952f7a54bde958e9dceb9d756f91f23ab750ea1d3be475728e72bab⟩,
⟨63,3,[w 92,w 9,w 136,w 104],hints 0x7c72a5f63e374f2b6563a774ef8dd6ba77492a67eba4748f91f23a4754ea9d3be4⟩
]
def nb17 : Array Node := #[
⟨63,4,[w 92,w 9,w 136,w 8,w 45],hints 0x252ca9952881eb4a37d8f59f1be374f2b2563a774f08e11ba774ef59ed3a773b28dd939d73af91d23a473af91f239d754ea9d3be4⟩,
⟨63,4,[w 317,w 92,w 9,w 8,w 45],hints 0x7c73f1f33e374f2b2563a774ef8dd6ba773b28dd939d73af91f239d754ea9d3be47acfb251bd6952f8ded3a7858e9e1039d⟩,
⟨63,4,[w 92,w 9,w 104,w 8,w 16],hints 0x7c6f8def220946f59f63d6952f7a163a774ef69d3bde75ae9dd3cac958e9dceb9d756f91f23ab75728e7ebab750ea1d3be4⟩,
⟨63,4,[w 117,w 92,w 9,w 8,w 16],hints 0x1f1be37bd2a6163a774ef69d3bde75ae9dceb9d756f91f23ab750ea1d3be47d8f5a54bde952f7a563a7958e9db53ab⟩,
⟨63,5,[w 92,w 9,w 8,w 16,w 45],hints 0x1eb2247ad3da51ca39ed5a1f63d6946f59ef4a37bd2a6b44a995328e54bde446f7a54bd67c6f79113e37bcf59ef4a94432a5d3ca374f2b2b44ac95928e563a743ee9e5642c858e9deb3a774f0b1d3cac7acf69d3c2f74f08def3de8470bdd6ba77bce9dd5d5375739651ca39cb46e72bab946eaea8a0e73aeadeb39d756871d5be47bcf91f221b7c8eadef3ab7c8e9dd43ab958ea1d5ba774ef92563e4⟩,
⟨63,5,[w 92,w 21,w 9,w 8,w 16,w 45],hints 0xf5a513ed7acf7a544a87bcf59ef3de950e9e55cab74f0b1d3ba77b4e9def3ad74f2de514a3946f55eb20e7bd2a1ef4a997ee9e563a7adb289b54a2738e71abbde68cf79d3cab74f2add5bab⟩,
⟨63,3,[w 21,w 9,w 8,w 699],hints 0x7ace71d1ba3754ea9d3bda74ef79d6ba77ace71ceb9d756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 21,w 698,w 9,w 8,w 16],hints 0x7ace71d1ba3754ea9d3bda74ef79d6ba7944e7113b9c950f7a55ba77ace71ceb9d756f91f23ab7c8e9dd43a875728a51bab⟩,
⟨63,5,[w 21,w 503,w 9,w 8,w 16,w 45],hints 0xe72513b2738f7a7cca27bcf59ce3de738e9e714a274eea9d53a77ace9def3ad944dd25122883ee720fb9c85ef7a11ba775728a51bab7ace71ceb9d756f91f23ab7c8e9dd43a8756d59abbab⟩,
⟨63,4,[w 21,w 134,w 105,w 8,w 16],hints 0x1ed3de7bd2a255bda94ef6a56bde956f79d53aa74ef79d6ba774f2aec03a77b4eadd5a0f756f91f23ab7572ae563ab7c8e9dd43a8⟩,
⟨63,5,[w 21,w 134,w 9,w 8,w 16,w 45],hints 0xf5a513ed7acf7a544a87bcf59ef3de95128a55cab4552adeb3da85ef7a17bde6f3289ba4a2738e7217bde85ef79d3ba775728a51bab7aceadd5a10756f91f23ab7c8eadd5be47c8eadd5be4⟩,
⟨63,4,[w 697,w 9,w 8,w 16,w 45],hints 0x7ad28df6bd67bd2a654bde7acf79ef4a974f2b2563a7754ea9d3bda74ef79d6ba775739651bab7aceadceb9d756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 517,w 21,w 9,w 8,w 16],hints 0x7ace71d1ba3754ea9d3bda74ef79d6ba77ace71ceb9d756f91f23ab7c8e9dd43a8764e72543de950f7a55ba7944eae51bab⟩,
⟨63,5,[w 329,w 21,w 9,w 8,w 16,w 45],hints 0xf5a513ed7acf7a544a87bcf59ef3de950e9e714a274eea9d3bd674ef79d6ba775728a51bab7aceadd5a11756f91f23ab7c8e9dd43a8944dd25122d738e72543de950f7a55ba76acead163ab⟩,
⟨63,4,[w 695,w 21,w 9,w 8,w 16],hints 0x1eb39c7ace71d53aa74ef69d3c23846e9deb39c73ae75d5be47c8eadf23a7750ea1eb39c7ace71ef3de846e9e11ba77c8eadf23ab⟩,
⟨63,3,[w 21,w 9,w 260,w 16],hints 0x7ace8def3a3754ea9d3ca774ef79d6ba743ae8dd23a4756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 21,w 9,w 8,w 16,w 348],hints 0x1ce39c944f79ef23084cf79ef3b2956e9dd3d80764e9dd3ca774ef79d6ba796eeadd5ca343ceadd5bb2756f91f23ab7c8e9dd43a8⟩,
⟨63,5,[w 21,w 105,w 9,w 8,w 16],hints 0x2543d67acf79ce39c7bcf59d1ca8738e8da1b9c754e9deb3aa74ee71d3a2a7acf69d3c2f74f08def3de8470bdd6ba77bce9e514dd9448b5ce39c463375d94a2738e7117ca8951289ef3de9452a2542287bcf7aa4b74957289d3ba743ef59eb3ab738e71d5bd673a849ce39d756f79d5be4950f91f23de7c8eae543ab7c944df23ab74ee9dd5b43750f91d3ba87572ddd5ce594528a72cb7946eae513ab⟩,
⟨63,4,[w 21,w 9,w 136,w 104,w 16],hints 0x2543a3974e8deb3a37bd2a2c13de754ea9d3cab74f2b655ba774ef79d6ba7440e8dd23a47572a254bab756f91f23ab7c8e9dd43a8⟩,
⟨63,5,[w 21,w 9,w 136,w 8,w 16,w 45],hints 0xe72513b273928a544a84672a1ce3a36f3289ba4a27ace71ef3de74f2ae55ba7754ea9d3cab74f08e11ba774f08e11ba775728a51bab442e71ceb9d756f91f23ab756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 624,w 9,w 8,w 16,w 45],hints 0x73928dd939c7bd2a2543de7a4e71d23a474f2b2563a7754ea9d3cac74ef79d6ba775728e6c3ab7ace71ceb9d756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 694,w 21,w 9,w 8,w 16],hints 0x7ace71d1ba3754ea9d3bda74ef79d6ba77ace71ceb9d756f91f23ab7c8e9dd43a87dae72543de956e9e55ba7944eae51bab⟩,
⟨63,5,[w 317,w 21,w 9,w 8,w 16,w 45],hints 0xe72513b2738f7a7cca27bcf49ef39c74f2ae55ba7754ea9d3cab74ef79d6ba775728a51bab444e71ceb9d756f91f23ab7c8e9dd43a8944dd2512367ace72543de956e9e55ba746aeadabbab⟩,
⟨63,4,[w 402,w 21,w 9,w 8,w 16],hints 0x1eb39c746e8dce3d6738f5a17bde85ef79eb39c73ae75d5be47c8eadf23ab756f91ce3d6738f5a17bde85ef79d3ba7756f91d5be4⟩,
⟨63,3,[w 21,w 305,w 8,w 16],hints 0x7b4f79ef4ba754ea9d3bda74ef79d6ba77b4eadd5a13756f91f23ab7c8e9dd43a8⟩,
⟨63,4,[w 21,w 9,w 8,w 16,w 319],hints 0x1ce39c950f79ef5827daf79ef4ba944e9dd3a39850e9dd3bed74ef79d6ba796eeadd5ca37d8eadd5a14756f91f23ab7c8e9dd43a8⟩,
⟨63,5,[w 21,w 9,w 104,w 8,w 16],hints 0x1a33d67acf79ce39c7bcf59d1a33738e8e514f69448d9ce39c4753d9f6ca2738e72a6374951289ef3de956e71d53a77acea9d3b9c74f2adeb3da74f0bdd3c237bcf7a11c2f75ae9def3a774f289d3cab4712ae55ca2956e9d143a7446f59eb3ab738e71d5bd673a855ce39d756f79d5be468cf91f23de7c8eae8c3ab7572ddd5cfd94528a7ecb7946eae513ab7c92fdf23ab74ee9dd5cbf750f91d3ba8⟩,
⟨63,4,[w 21,w 507,w 9,w 8,w 16],hints 0x1eb39c746e8dce3d6738f5a17bde85ef79ce3d6738f5a17bde85ef79d3ba77ace71ceb9d756f91f23ab7c8eadd5be47c8eadd5be4⟩,
⟨63,4,[w 21,w 9,w 693,w 8,w 16],hints 0x1eb39c7ace71eb39c7ace71ef3de754ea9d3bda74f08e11ba774f08e11ba77ace71ceb9d756f91f23ab756f91f23ab7c8e9dd43a8⟩,
⟨63,5,[w 117,w 21,w 9,w 8,w 16],hints 0x2543d67acf79ce39c7bcf59d1ca8738e8e55b9c754e9deb3aa74ee71d3cab7acf69d3c2f74f08def3de8470bdd6ba77bce9d123d67aceadce39c756f59cea16738e75d5bde756f92543e47c8f79f23ab950eadf24bf7c8eadd3ba77572fdd43e474eea299b74765289ce39c47b2a2544a27bcf7a514a89508d9ef3de4792ae55ca274ee9e514ab9568b5d3ba79455b6514b7756eae5bd6f947289d5bab⟩,
⟨63,6,[w 21,w 9,w 8,w 16,w 45],hints 0x6e8e711f39c6e9376514a26e9375ba3b26e8e725139c6e8f7a513de6e92a1ba4a86e92a2514a86e8f791dbde68d2a1eb3d646ef79ce39c68cf79eb3a34692a1ce3a36e8e9e513a76e92adba4ab6e92ae514ab6e8e9d193a76872adce3aa45ce9deb3aa686e9dce3a74572adeb3da686e9e17ba768d08def3de68708e17bad452e9def3a76d4eae5bbab6d5396514a26d53965bca36d4eae513ab44c895eb3d6434eadce39c432eadeb39d43085dce39d6aeeadef3ab68cf92543e468cf91ef3e4416eae543ab414f925fbe4686eadd3ba7686eae5fba86acf91d3ba8⟩,
⟨65,5,[w 692,w 60,w 62,w 68,w 58,w 69],hints 0xe161fbb270b22e1fc42884f59c2b88710e9e1fc5c74eea9c2ba770ae9e09bac74f0fe34c3f91ae15ce38573d1a649c528d2f0634ba787f1721fc5c70ae71c2b9c8a524e2949397ee9dc7b8f⟩
]
def nb18 : Array Node := #[
⟨65,5,[w 99,w 60,w 62,w 68,w 58,w 69],hints 0xe161fbb270b22e1fc42884f59c2b887111721fc41882e71c2b8770f24e2946d8dae3e2644b71ee41c838f738e3df1b9371ef065fb8f9170fe45c3f738e15ce38592714a49c5274ee9e34b8f⟩,
⟨65,4,[w 60,w 691,w 68,w 58,w 69],hints 0x70f0fdd93879170fe214427b4e1dc638c74f0fe20ba770ee15c3c9574f04dd63a789913225c8d70ee19c3b9e89724e2844b71ee3e273a7⟩,
⟨65,5,[w 601,w 60,w 62,w 68,w 58,w 69],hints 0xe721fbb273922e1fc42885031ce3a2744e9e1fc4174eea9d53a792ae9e09bac74f1322644b91b12dce39e89724e2844b896e9e273a76ed0fdb943f70ae159ec52681149bd3a7484e9dc7b8f⟩,
⟨65,5,[w 60,w 62,w 68,w 58,w 442,w 69],hints 0x10fe45c3f916e161fbed70ae71c2c8b87f10a214938a514a49bd670ae21c43a787f105d3c9574ee9e4abbe70ae1dc3ba7826eb1d3b8f9170fdc7c4b71ee15c7b9e71ef8dc9b8f71ee9e5fb8f⟩,
⟨65,5,[w 832,w 60,w 62,w 68,w 58,w 69],hints 0xe721fbb273922e1fc42885031ce3a2744e9e1fc4174eea9d53a792ae9e09bac74ee3e45c3f71ee41c7b9c71ef8dc9b8f71ee9e5fb8f87f22e1fc8b70ae16294938a524e5fba797ee9e25b8f⟩,
⟨65,5,[w 690,w 60,w 62,w 68,w 58,w 69],hints 0xe161fbed70b22e1fc42884f59c2b88710e9e1fc4174eef9c2b8770ee9e09bac74f1322644b91ae41c2c4b89724e2844b896e9e273a76ed0fdb943f738e159ec52681149d3c9574f255c7b8f⟩,
⟨65,4,[w 62,w 839,w 68,w 58,w 69],hints 0x70b0fdf6b859170fe214427ace15c438871f13225b8f720e41c7c4b71ef8dc9b8f8b90fe20c4173ce15c3b8792714a36c6d74ee3e2738f⟩,
⟨65,5,[w 60,w 689,w 62,w 68,w 58,w 69],hints 0xe161fbed70b22e1fc42884f59c2b887111721fc41883255c2b8792714a36c6d6ed0fdb943f738e159ec52681149d3ba771f13225b8f720e41c7c4b71ef8dc9b8f71f1a62738f71ede923b8f⟩,
⟨65,5,[w 60,w 62,w 68,w 58,w 498,w 69],hints 0x11721fc5c87ee721fbb2738e15c2c8b87f10a2145292724e2940c738e89d13a787f171d3c9574ee71d3b8774f04dd63a771f13225b8f896e3dc7c4b77ce3dc7b9e71ef8dc9b8f71ee9e34b8f⟩,
⟨65,5,[w 717,w 60,w 62,w 68,w 58,w 69],hints 0xe161fbed70b22e1fc42884f59c2b88710e9e1fc5c74eea9d3b8574f04dd63a771f13225b8f720e41c7c4b71ef8dc9b8f71ee9e34b8f8b90fe2e43f738e1649c5292714a4aba78d2e3e34b8f⟩,
⟨65,5,[w 810,w 60,w 62,w 68,w 58,w 69],hints 0xe721fbb273922e1fc42885031ce3a27451721fc41882ea9ce49592714a36c6d71f13225b8f77ce3dc7b9e71ef8dc9b8f71f1a62738f6ed0fdb943f70ae159ec52681149d3ba771f12dc7c4b⟩,
⟨65,4,[w 98,w 60,w 62,w 58,w 386],hints 0x70ae2249ba774f1b5d1388718e3225b8f71f12dc438f71ee91c7ba789ce3e1fc8b885109f6b8887ee9e20ba7898e3e25b8f⟩,
⟨65,5,[w 60,w 62,w 58,w 386,w 69],hints 0x29a48b91714a1fc3f8a522e2153487f109c424c7113421fc3f9a14d1f6b8887ee219ed5470ae222938874f171d3c9587f0fe4ac5c882e9e1fba768124e49ba78a4e9dd3c9374ed022946d92ae89d13a7710e21d3ba2719255c438c71f0fdc7c4b91713225c3f896e3e45b8f89714a25b8f926e3dc7c5271f12e49c4b896e21c438f744e3dc7b8871f12dd13a471f2fdc7c6974ee9e34cbf89ce3dd3b8f⟩,
⟨65,4,[w 313,w 98,w 60,w 62,w 58],hints 0x754e15c3b87720e41c7b9e71ee9e2738f832e161fba7882e9e2638f896e3dc43888a4e9e36ba7926e3e2838f9170fe21442⟩,
⟨65,5,[w 313,w 60,w 62,w 58,w 69],hints 0x1c2a4e70b3761fc3f9bb5520cb8587ee15d3c5c74f2561fc3f92b17220ba787ee9e4ab9c754e9dc2b8574ee71c3c9570ae1dc7c3f71f12e45c4c8970fe25b8f916e3e25b85720e3dce39071ee15c7c4b738e79c7cbf71f1a5d3ba78d32fe2738f74ee3eaa48b91714a1fc3f8a522e2155487f10a9a33d711149c2b888a52562949374ee9e49c958db149d3ba7926cf649c5271ee3e2933d8a124dc7b8f⟩,
⟨65,4,[w 162,w 98,w 60,w 62,w 58],hints 0x1d5388718e31c839071ee91c7ba789ce3e0cb88884e9e233a7898e3e25b8fa68e22293a78dae9e49b8f8a0e3e45c42⟩,
⟨65,4,[w 133,w 98,w 60,w 62,w 58],hints 0x1d5388718e31c839071ee91c7ba789ce3df6b88930e9e4aba7896e3e25b8faa8e2236ba7926e9e25b8f896e3e21442⟩,
⟨65,5,[w 98,w 60,w 62,w 68,w 58],hints 0x2293d67ac939c2b85498f59c445270ae224ab9c754e9dc2b8574ee71c3c9570ae1dd3c9374f04e2941382724dd63a78a4e9e25b85720e3dce39071ee15c7c4b738e79c7c5271ef8e49be37c7149c9b8f926e3dc7cbf71f1a5d3ba78d32fe2738f74ee3db93727650fdc2b8587f14a1fc8b4a322e45c528850fd2844287f2561fc5c74ee9e2e4958830fdd3ba791712e2643f71ee3e1fc4b89722dc7b8f⟩,
⟨65,6,[w 60,w 62,w 68,w 58,w 69],hints 0x6e4e15293856e53761fc3f6e5375b93b26e4e161fb856e4dca45c8b6e514a1fc3f6e514a45c426e4dca1fc42681149eb3d667a93dc2b85680935eb38867b149c2b886e4e9e2e3a76e52561fc3f6e52562e4416e4e9e1fba7497255ce3aa494e9dc2b85492e9dce387491255c2b8767ae9e49ba768104e2941368104e49bac67ae9e293a76e4e3e1fb8f6e512e45c4c6e512e1fc4b6e4e3e45b8f48d12dc2b9048ae3dce390488e3dc2b8f48712dce39e67ae3e2938f680f8e49be3680f8e2939367ae3e49b8f482e3e5fb8f4811a5d3ba76f51a65fc4e6f4e3dd3b8f⟩,
⟨66,5,[w 459,w 63,w 67,w 61,w 59,w 66],hints 0xe161fbb270af7a1fc797bcf91c2bde70b22e1fc40880e71c2b8670d045ef3e07c10fe42c3f918e15eb3857aefe642bde89d25e2748587f1e61fc7970af59c2bd6950f7a2749789d25dc8390⟩,
⟨66,5,[w 102,w 63,w 67,w 61,w 59,w 66],hints 0xe161fbb270b1e61fc43886f59c2b8971322e1fc40880e71c2b8670d13a4bc8289ce422644c720e3dc83907acfe654390720ea9c8b909170fe45c3f7ace15eb3857bcf7a4bc4e92f13a42b90⟩,
⟨66,4,[w 63,w 67,w 426,w 59,w 66],hints 0x7130fdf6b897bd0fe21bde712e15c4c929170fe20440746e25c5b8b822f79f03e08971322648c712e21c4bd7720e42293de89925e26c4c⟩,
⟨66,5,[w 688,w 63,w 67,w 61,w 59,w 66],hints 0xf5a1fbed7acf7a1fc437bcf91f23de92522e1fc40881031eb3d87b1045ef3e07c112e2644c919131eb3d7898f7a293de89925e26c4c6ef0fdb9c3f70ae15bd3de4acf799f44e67f139c8390⟩,
⟨66,5,[w 63,w 67,w 61,w 59,w 724,w 66],hints 0x10fe45c3f916e161fbb270af59c2bde87f10def4927bcf7a493f570ae25c4c8b87f1022049789d13a4bb9c70ae19c34117bcf81f03909170fdc844c720e15c83d7720f7a54390720ea9c8b90⟩,
⟨66,5,[w 757,w 63,w 67,w 61,w 59,w 66],hints 0xf5a1fbed7acf7a1fc437bcf91f23de92522e1fc40881031eb3d87b1045ef3e07c0e4245c3f720e3dc83d6720f7a54390720ea9c8b9087f22e1fc8b70ae16543de950f7a2749789d25e26390⟩,
⟨66,5,[w 650,w 63,w 67,w 61,w 59,w 66],hints 0xe161fbb270af7a1fc437bcfd5c2b8971322e1fc40880e71c2b8670d045ef3e07c112e2644c918e3dc2c4c898f7a293de89925e26c4c6ef0fdb9c3f7ace15ef4927bd2499f44e67f139c8390⟩,
⟨66,4,[w 103,w 63,w 61,w 59,w 349],hints 0x70ae1a4bbe07c1139ec386716e2e26390721131c3390720f65c83e08a4e421fc8b881101d938687ef8221be0898e4226390⟩,
⟨66,5,[w 63,w 61,w 59,w 349,w 66],hints 0x297c8b91713a1fc3f89d22e2052f87f101c325b70d33e1fc3f99f4bdd938687ee199f54d70ae1a273867c11e5f049287f0fe49479886f821fbe067f25e4bbe089cf81f04977c0cfe2744e924f61ec3e070ce19f03d8717249c338b7210fdc844c9171322643f898e4245b9089913a2639092ee41c844e7211324bc4c898e19c33907b0e41c8386721131ec3d97212a1c84857c0f8242ca88a4e41f0390⟩,
⟨66,4,[w 311,w 103,w 63,w 61,w 59],hints 0x7c8e15c4b8971ee41c83d7720f8229390836e161fbe0886f8226390898e41c338689cf82413e092ee4226b909170fe20440⟩,
⟨66,5,[w 311,w 63,w 61,w 59,w 66],hints 0x1c2a5d70b3da1fc3f9ed5360db8587ee15f04797c124a1fc3f9251e621be087ef82493d67c8f81c2b857c0f59c4c9270ae25c843f72113245c4c8990fe26390916e422638571ee41eb390720e15c844c7acf5dc84a8721215f03e090b2a2293907c0e42a6c8b91713a1fc3f89d22e2054d87f10297b3e70d139c2b8689d24a274977c0f824bc92905139f03e092ecfa4bc4e720e422733e89b25dc8390⟩,
⟨66,4,[w 67,w 61,w 648,w 59,w 66],hints 0x70b0fdd93857211322639071ee41c844c8f30fe21c437aee15c4b897bce42293909170fe20440738e15c3386754e41c8b9089d25e4144e⟩,
⟨66,5,[w 63,w 67,w 823,w 61,w 59,w 66],hints 0xe161fbb270b1e61fc43887249c2b896ef0fdb9c3f7ace15ef3de9170fe20440738e15c338689d25e4144e89ccf99fc4e7211322639071ee41c844c72121629390720de92fb90720ea9c8b90⟩
]
def nb19 : Array Node := #[
⟨66,5,[w 63,w 67,w 61,w 59,w 647,w 66],hints 0x11e61fc7987ef5a1fbed7ace15c2bde87f1e5ef4927bcf59ef3899170fe2044089d25e4bc4e818f59ec3d8822f79f03e072113226390898e41c844c7eae41c83d7720f7a42b90720ea9c8b90⟩,
⟨66,5,[w 646,w 63,w 67,w 61,w 59,w 66],hints 0xe161fbb270af7a1fc797bcf91ef3859170fe20440738e15c3386822f79f03e07211322639071ee41c844c720f7a42b90720ea9c8b908f30fe3cc3f7ace16493de92f13a4bc4e90ae4242b90⟩,
⟨66,5,[w 645,w 63,w 67,w 61,w 59,w 66],hints 0xf5a1fbed7ad1e61fc43886f91eb4929170fe20440818f59ec3d889d25e4144e721132263907eae41c83d772121629390720ea9c8b906ef0fdb9c3f70ae15ef3de67d1399fc4e721131c844c⟩,
⟨66,4,[w 123,w 103,w 63,w 61,w 59],hints 0x1f2386716e2dc7b90720f65c83e08a4e420db86880f8222be0898e4226390a5ee1a273e0904f824bb9089ae4245c40⟩,
⟨66,4,[w 268,w 103,w 63,w 61,w 59],hints 0x1f2386716e2dc7b90720f65c83e08a4e41d938692cf82493e0898e4226390a9ae1a273e092ef8226390898e4220440⟩,
⟨66,5,[w 103,w 63,w 67,w 61,w 59],hints 0x2493d67c8f79c2b857bcf59c4c9270ae262739c738975c2b854b6e71c344e70ae1a2741182325def3de92f045f044e7bcf822638571ee41eb390720e15c844c7acf5dc84a8721215ef3de90b2a2293907bce41c844e720eaa4bbaa755139c8b9092ee41b9b737650fdc2b8587f24a1fc797bcf7a3cc928870fdef3de87f13a1fc8b4cb22e45c4e8810fd324409171322643f720e421fc4c89922dc8390⟩,
⟨66,6,[w 63,w 67,w 61,w 59,w 66],hints 0x6e6e15333856e73761fc3f6e7375b9bb26e6e161fb856e6f7a3cbde6e724a1fc3f6e724a3cc436e6f7a1fbde4c7249eb3e44c4f79c2b854c2f79eb3894c1249c2b896e6dce45c8b6e713a1fc3f6e713a45c406e6dce1fc4067f139ce39c67c979c2b8567e971ce38667d139c2b8667f13a08c1167d25def3de67f25e08be067d139ef3e06e6e421fb906e713245c4c6e71321fc4c6e6e4245b904b5131c2b8f4b2e41eb3904b0e41c2b904af131eb3d74aae42543904a9215ef3de6f5216544526f4e41ef39067ce422739067eeaa4bbaa67eeaa2739167ce424bb90⟩,
⟨68,3,[w 10,w 7,w 20,w 626],hints 0x7ace71cfb9f77ce71cf39e7c2eb5e3bc7752ea9d53d7754f85d63aa754f15d5baa⟩,
⟨68,4,[w 644,w 10,w 7,w 20,w 15],hints 0x7ace71cfb9f77ce71cf39e7c2eb5e3bc7752ea9d53d7754f85d63aa754f15d5baa8b8e713439c8b8eb62fbad8d2f8e353aa⟩,
⟨68,5,[w 643,w 10,w 7,w 20,w 15,w 35],hints 0xe722e3b2738eb62e45f75af59ce39f73ef8e7e45c7c6ef9ce3be738f85d6be375aeaa7245c754ea5d53aa7acea9f0bac754ea9f1bab8b8dd62e26977ce71df39c6a6eb5a93ad7f8f8de2baa⟩,
⟨68,5,[w 847,w 10,w 7,w 20,w 15,w 35],hints 0xe722e3b2738f862e4797c2f59ce3e1738f8e34c697c6ef9ce39e73cf85f1be38d317242c5ca24e71eb39c7aefea42be17f8f8df23e48b91e62e479738f59ce3d675aeb634be38d2f8dd53aa⟩,
⟨68,3,[w 128,w 101,w 7,w 94],hints 0x7c2eb5e3bc78d4eb66d3ad8d2f8e353e3754f85d63aa754f15d0baa7551a9d93aa⟩,
⟨68,4,[w 128,w 101,w 7,w 20,w 15],hints 0x1ebbad75a9b1ebbe37c71a5f0bad78ef1e353d78c6f5e353ad8beeb634be38d4f8dd4baa754f85d63aa754f15d5baa7551aabfbaa⟩,
⟨68,4,[w 128,w 10,w 7,w 94,w 35],hints 0x1d6c5f7d4eb5f1c698d2f8df0bad78ef1e31c6a8d49b1d6be175af85fe3e37f8f8dcfc5f764e7dcfbe175ae7dcfbc0742e85d53aa⟩,
⟨68,5,[w 128,w 10,w 7,w 20,w 15,w 35],hints 0xf5a2e3ed7aceb62e45f75af59d6bad4dcf8e34c697c6f59f1be38d2f85d6bc778f1723546a4db1a9eb3d775af85d6be17f8f8dfe3e36f1171bac5c738e71d6be175af85fe3e37f8f8dd53aa⟩,
⟨68,4,[w 10,w 7,w 632,w 15,w 35],hints 0x7ad17df6bd675b39e2fbad7aceb5cfb9f7c71a634be37acf8df1c697c2eb5e3bc775517a2fbaa752ea9d53d7754f85d63aa754f15d5baa⟩,
⟨68,4,[w 573,w 10,w 7,w 20,w 15],hints 0x7ace71cfb9f77ce71cf39e7c2eb5e3bc7752ea9d53d7754f85d63aa754f15d5baa764e722e3ad8beeb634be38d2f8e353aa⟩,
⟨68,4,[w 310,w 10,w 7,w 94,w 35],hints 0x75b17df53ad7c71a634be37c2eb5e3bc7755391d8baa754f85d63aa754f15d03aa73eeca2fb9f7eae7dd0ba1780e7e353aa⟩,
⟨68,5,[w 310,w 10,w 7,w 20,w 15,w 35],hints 0xf5a2e3ed7aceb62e45f75af59d6bad4e4f8e34c697c6f59f1be38d2f85d6bc778eeaa7245c754ea5d53d6754f85d63aa754f15d5baa8b8dd62e271738e71a9bad4e0eb634be38d2f8e353aa⟩,
⟨68,4,[w 705,w 10,w 7,w 20,w 15],hints 0x1eb39c73ee7ddf39c77ce71f0bad7c2eb5d4baa754f5dd53e1758ea9d53c578aea9df39c77ce71f0bad7c2eb5f1be378aea9e2baa⟩,
⟨68,2,[w 91,w 10,w 322],hints 0x754f15d5baa742f01f0ba1754ea5d53e1⟩,
⟨68,3,[w 10,w 322,w 20,w 15],hints 0x4eae79d0ba177ce79f1b9e7c2eb5e3bc7752ea9d5463754f85d63aa754f15d5baa⟩,
⟨68,3,[w 91,w 10,w 7,w 323],hints 0x1efbe37c69d5fabaa754f5dd53c5756ea9cfb9f78ef1df0bad754eb1d53e1⟩,
⟨68,4,[w 10,w 7,w 20,w 15,w 323],hints 0x1ce39c8f2eb5d6c5f4eeeb5d6bb28b8f8df1a76794f8df1bb27c2eb5e3bc78d4ea9d557f764ea9d5463754f85d63aa754f15d5baa⟩,
⟨68,4,[w 101,w 10,w 7,w 94,w 15],hints 0x7ace7de039f742e85f0bad78ef1dd4baa7549b1d53e1758ea9d53c5756eaa2fb9f764e7e2fbad9b4eb634be38d2f8e353aa⟩,
⟨68,4,[w 91,w 101,w 10,w 7,w 15],hints 0x7bef8df1c697eaea9d53d7754f15d5baa8bef593bbd68d2f8e34be38d4ea9cfb9f78ef1df0bad754eb1d53e175b17e73bad⟩,
⟨68,5,[w 101,w 10,w 7,w 20,w 15],hints 0x13d3d67aceb5ce39c75af59cfa79738e7e34bbe77cf8dce39c7c6ef9cf469738e7a34be17c2f8dd6bad7c6f85e3c6975af1da239c752ea9eb3aa754e71d526d7acf5dd53ad755449f0be1688eb5d63aa7c2ea9d53fc754f15f1bc578aff1d5baa7c6eaa2e4dd8b89c5ce39c4f1375d945c738e722e4e78b91e5d6bad8f339e2fc5c75aeb53a4698d3171f1be38b91a634a697c6f8ea43758d5171d53aa⟩,
⟨68,5,[w 10,w 641,w 7,w 20,w 15,w 35],hints 0xe722e3b2738eb62e47975af59ce39f73f17234c69a2eef9ce39e73d1a5d6bc78f31723cc5c7ace71eb39c7c2eb5f1be37551aa353aa752ea9d53d7755215d63aa754f15d5baa75521642baa⟩,
⟨68,3,[w 91,w 10,w 138,w 100],hints 0x7c71a5f53e37551aa353aa754f15d5baa7431a67dba1742f01f0ba1754ea5d53e1⟩,
⟨68,4,[w 10,w 138,w 100,w 20,w 15],hints 0x13eb9e742e8634b9e8fee7a34bad8beeb5df39e7c2eb5e3bc77c71a6c0be3752ea9d546a754f85d63aa7551aa353aa754f15d5baa⟩,
⟨68,4,[w 91,w 10,w 138,w 7,w 35],hints 0x232c698d29f5eb45f7d4f59f1be37551aa353aa754f15e2baa754f15e2baa73f17dd939f73ef85d0ba173ef01f0b9f754ea5d53e1⟩,
⟨68,5,[w 10,w 138,w 7,w 20,w 15,w 35],hints 0xe722e3b2738eb62e45f75a9fdce39f73f17234c694fd1a5ce39e7c2eb5f0bad6f1171bac5c77ce71f0bad7c2eb5f1be37551aa353aa752ea9d546a754f85d63aa754f15e2baa754f15e2baa⟩
]
def nb20 : Array Node := #[
⟨68,4,[w 10,w 7,w 640,w 15,w 35],hints 0x73917dd939c75b17e6d3ad7ace71cfb9f7c71a634be3780e71d0ba17c2eb5e3bc77551aa353aa752ea9d546a754f85d63aa754f15d5baa⟩,
⟨68,4,[w 639,w 10,w 7,w 20,w 15],hints 0x7ace71cfb9f77ce71cf39e7c2eb5e3bc7752ea9d53d7754f85d63aa754f15d5baa7dae722e3ad8beeb634be38d4eaa353aa⟩,
⟨68,4,[w 249,w 91,w 10,w 7,w 35],hints 0x7c73f1f43e37551aa353aa754f15d5baa73f17dd939f73eefdf0b9f754ea5d53e17acfaa2fbd68d2f8debbaa7eaea9e039f⟩,
⟨68,5,[w 249,w 10,w 7,w 20,w 15,w 35],hints 0xe722e3b2738eb62e45f75aa0dce39f73ef8e7e45c7c6ef5f1b9c7c2eb5e3bc77551aa353aa752ea9d546a754f85d63aa754f15d5baa8b8dd62e28277ce7140bad6a4eb634be38d4eaa353aa⟩,
⟨68,4,[w 835,w 10,w 7,w 20,w 15],hints 0x1eb39c73ee7ddf39c73ce79f0bad78ef1dce3d6738f59d6be175af85fe3e37f8f8dce3d6738f59d6be175af85fe3e37f8f8dd53aa⟩,
⟨68,2,[w 222,w 7,w 94],hints 0x7c2eb5e3bc7754f85d63aa754f15d0baa⟩,
⟨68,3,[w 222,w 7,w 20,w 15],hints 0x7aeeb5d6a867aef8df1c7f7c2eb5e3bc7752ea9d53d7754f85d63aa754f15d5baa⟩,
⟨68,3,[w 10,w 7,w 94,w 229],hints 0x1eb39f780e7dd0ba17c2eb5e3bc7752ea9d5286754f85d63aa754f15d5baa⟩,
⟨68,4,[w 10,w 7,w 20,w 15,w 229],hints 0x1ce39c8f2eb5d6c5f7d4eb5d6a888d2f8df1d817daf8df1c7f7c2eb5e3bc78b8ea9d5287796ea9d546a754f85d63aa754f15d5baa⟩,
⟨68,4,[w 10,w 100,w 7,w 94,w 15],hints 0x7ace7de039f742e85f0bad78ef1e2fb9f510e7e2fbad7e4eb634be3752ea9d546a754f85d63aa754f15d5baa7551aa353aa⟩,
⟨68,4,[w 91,w 10,w 100,w 7,w 15],hints 0x7bef8df1a7d8bef59f53d68d2f8dfabaa754f5dd53c5756ea9d546a8d4ea9cfb9f78ef1df0bad75b17e7dbad754eb1d53e1⟩,
⟨68,5,[w 10,w 100,w 7,w 20,w 15],hints 0x145bd67aceb5ce39c75af59cfa8a738e7da2bbe77cf8dce39c7c6ef9cf27e738e79a2be17c2f8dd6bad7c6f85e3d1775af1e2e4f68b8a09ce39c5133d9f6c5c738e722e4fb8b91e5d6bad8f33ee2fc5c75aeb6a5b758d3171f1be38d4e71d4baa7acea9d539c7551a9eb3d7754eb5d54857c2f8642bad758ea9f0baa754ff1d53c57c6f15e2bfc756ea9f1baa755171d546a50b1aa3545c8d4ea934baa⟩,
⟨68,4,[w 7,w 94,w 637,w 15,w 35],hints 0x73f17dd939f7551aa353aa752ea9d546a75917e6d3ac7aee7df0baa7c91a634be4780e7dd0ba178aea9d5baa8d2eb1e33c6⟩,
⟨68,4,[w 636,w 7,w 94,w 15,w 35],hints 0x73f17dd939f7c317e03be17ace7df24698d2f91e039f742e85f0be47c91a5d546a8d4ea9d4baa7551a9d63aa754f15d5baa⟩,
⟨68,4,[w 91,w 10,w 7,w 94,w 35],hints 0x1eb45f7d4f59f1c698d2f8defbe37c71a5d546a8d4ea9d53d67aeea9d53c5756ea9cfc5f764e7dd6b9f73ef01d0ba1754ea5d546a⟩,
⟨68,4,[w 106,w 10,w 7,w 94,w 15],hints 0x1eb39f780e7dd0ba17c2eb5e3bc7752ea9d546a754f85d63aa754f15d5baa764e7db5bad8d2f8e34be38d4eaa353aa⟩,
⟨68,5,[w 10,w 7,w 94,w 15,w 35],hints 0x1cfa9073f3822fc5f9c1479d939f8bee7dd6d5075b39e2fc5f9cf4726d3ad8beeb68d28f7aceb5cfb9f7c717df1c69a3d1a634c5f8d2f8d453e38d2f01e03e373ee7df1bc07431a5cfba18d2f85f0be375aeb5f1be178f1a5d6bc775517dd546aa3d1aa3545f8d4ea93cbaa8d4e7dd4baa4e4ea9d539f7551a93746a754eb5d528e7c2f8546bad758ea9f0baa754ff1d53c57c6f15e2bfc756ea9f1baa⟩,
⟨68,5,[w 10,w 7,w 94,w 20,w 15,w 35],hints 0xe722e3b27391e62e45f8bea3dce39f6d31729945c7ace71d6bad7c71a634be377ce71cf39e8d2f8df1c698d2f8df1c697551aa353aa752ea9d546a75521636baa754d4da23aa754f15d5baa⟩,
⟨68,5,[w 10,w 7,w 20,w 15,w 785,w 35],hints 0x11e62e4798b8f5a2e3ed7ace71ce3ad8b91e5d6d1a75af59d6b9f7c71a634be38d2f8df1c697acf8df1c697c2eb5e3bc77551aa353aa8d4ea9d546a7eaea9d53d7754f85d63aa754f15d5baa⟩,
⟨68,5,[w 630,w 10,w 7,w 20,w 15,w 35],hints 0xe722e3b2738eb62e47975af4dd6b9c7c71a634be377ce71cf39e7c2eb5e3bc77551aa353aa752ea9d546a754f85d63aa754f15d5baa8f31723cc5c7ace72a83ad908f8e423e390aeaa42baa⟩,
⟨68,4,[w 91,w 10,w 635,w 15,w 35],hints 0x7ad17df53d67c71a634be37bef8df1c697551aa353aa7eaea9d53d77f8ea9d53e47c317e7dbe1742e85e3bc77551a9d53e1⟩,
⟨68,4,[w 91,w 10,w 687,w 15,w 35],hints 0x7ad17df53d67c71a634be37bef8df1c697551aa353aa7eaea9d53d7754f8df23aa78f17e75bc773ee7df0bc7754f19d546a⟩,
⟨68,4,[w 106,w 91,w 10,w 7,w 15],hints 0x1efbe37c71a5fabaa754f5dd53c5756ea9cfb9f78ef1df0bad754eb1d53e17d4f5a34be38d2f8e353aa8d4ea9b4bad⟩,
⟨68,5,[w 91,w 10,w 7,w 15,w 35],hints 0x1eb2977ad3da2fc5f9ed5c1f53d68bef59f1c5f7c71a6b84698d317e34be3516f8e34bd67bef8d41be37c6f59f1c694ff1a5d545f7551aab846a8d517e353aa4f4eaa353f57eaea9eb3aa754fd5d546a7acf5dd53fc754f15f1bc578aff1d5baa7c6ea9d6d5275b39e2fc5f9cf46a73bad8beeb6a828f73eeb5eb39f75aa59e3be17c6f1df0a957c2eb5f1bad7c2ea9d53ad8d4eb1d6baa754f86353e1⟩,
⟨68,5,[w 91,w 10,w 7,w 20,w 15,w 35],hints 0xf5a2e3ed7ad1e62e45f8bef4deb28f7c71a634be37acf8df1c698d2f8df1c697551aa353aa7eaea9d53d775521636baa754f15d5baaad9171b4c5c738e71d6bad6a4f8da2be37551a9d546a⟩,
⟨68,4,[w 572,w 10,w 7,w 20,w 15],hints 0x1eb39c73ee7ddf39c73ce79f0bad78ef1dce3d6738f59d6be175af85fe3e37f8f8dce3d6738f59d6be175af85fe3e37f8f8dd53aa⟩,
⟨68,4,[w 10,w 638,w 7,w 20,w 15],hints 0x1eb39c73ee7ddf39c77ce71f0bad7c2eb5df39c77ce71f0bad7c2eb5f1be3752ea9d53d7754f85d63aa754f15e2baa754f15e2baa⟩,
⟨68,5,[w 106,w 10,w 7,w 20,w 15],hints 0x14bbd67aceb5ce39c75af59cfa90738e7e34bbe77cf8dce39c7c6ef9cf469738e7a34be17c2f8dd6bad7c6f85e3c6975af1e3539c752ea9eb3aa754e71d546a7acf5dd53ad755215f0be190aeb5d63aa7c2ea9d53fc754f15f1bc578aff1d5baa7c6eaa99375765171ce39c8b95b22e47975aeb63cd6e8bf171d6bad5371a634c5c7c6f8e2e4698d2a09f1be35351aa3545c754eaa2e46a8d49c5d53aa⟩,
⟨68,6,[w 10,w 7,w 20,w 15,w 35],hints 0x6eae714e39c6eb3762e45c6eb375babb26eae722e39c6d2eb63cbad6d339e2e45c6d339e3cc5f6d2eb62e3ad532a61eb3d6528eb5ce39c526eb5eb39f524a45ce39f6eaf8e2e3e36eb1a5bac696eb1a62e4696eaf8d463e368b1a5df3be508f8dce39c68af8ddf39e5011a5ce39e68b1a5f0be16a4f8dd6bad68af8df0bc74f91a5d6bc76eaeaa2e3aa6eb1a9bac6a6eb1aa2e46a6eaea93dbaa6891a9ce3a94e6ea9eb3aa688ea9ce3aa4df1a9eb3d7688ea9d6baa4d7215f0be1689215d6bac6a6ea9f0baa688ea9fe3aa68af15f1bc5688f15fe3ab4d4ea9f1baa⟩,
⟨69,5,[w 634,w 22,w 23,w 28,w 25,w 5],hints 0xf79d93e77bce9df6baf74ee9def3ad74ef8dd93eb7c6f79f1be3824f8dd3c9774ee4226396720e41ef452720e41e2ba7720e39c83e3764fb5d93ed950f7a543de74f04dd3c1371ee3dd5390⟩,
⟨69,5,[w 161,w 22,w 23,w 28,w 25,w 5],hints 0xf79d93e77bce9df6baf74ee9def3ad74ee3e25b9571ee3dfe39471ee3dd3c4e71eea9f6bb1754ea9ef493754e9dd53aa828e39c7baa7daec9f6bb27bd045ef41197ee9e5fba77c6e3dc8390⟩,
⟨69,5,[w 633,w 22,w 23,w 28,w 25,w 5],hints 0xf79d93e77bce9df6baf74ee9def3e174ee3e25b9571ee3df1be371ee3dd3c4e71eec9f6bb2806fe642bde74f04dd3c1471ef8dc7be4764fb5d93ed950f79d3c1374f04dc7be371ef8dc8390⟩
]
def nb21 : Array Node := #[
⟨69,5,[w 164,w 22,w 23,w 28,w 25,w 5],hints 0xfb5d942684ce9df6baf74ee9e09bad74ee3e25b9571ee3df1b9471ee3dd3c4e71ee4226396720fe654390720ea9d539071ee41c83aa7daec9f6bb27bcf7a09ba7826e9df1b8f7c6e3e42b90⟩,
⟨69,5,[w 181,w 22,w 23,w 28,w 25,w 5],hints 0xf7a493e77bce9df6c1a74ee9def3ad74ee3e25c4b71ee3df1b9471ee3dd3c4e71ee41f6b96720f7a54390720ea9d539071ee41c83aa764eca543de950f7a55ba7956e9e25b8f896e3e26390⟩,
⟨69,5,[w 22,w 23,w 28,w 25,w 5,w 528],hints 0xfb5d93de925249ef3de765099ef41374ee9e09ba792aebdd3ba77bceb5d3be371ee3df1b8f896e55c7b8f7c6e51c7b8f74f139c7b90720eca26396898f7a293de74f04dd3c1371ef8dc7be3⟩,
⟨69,4,[w 22,w 23,w 28,w 568,w 5],hints 0x7bd249f3bde74efb60d3a7822e9dd3be171f12e25b8f7bce3dc7c1271ee9e2738f89313226403720e42293de74eeb1d3c1471ee4dc7be4⟩,
⟨69,5,[w 745,w 22,w 23,w 28,w 25,w 5],hints 0xf7a493e77bce9df6c1a74ee9def3ad74ee3e25c4b71ee3df1b9471ee3dd3c4e71f126263ed898f7a293de74f04dd3c1371ef8dc7be3764ec9bb3de548f79d3c1374f04dc7be371ef8dc8390⟩,
⟨69,4,[w 392,w 22,w 28,w 25,w 5],hints 0x7bceca0c3de74f25dd7ba774ef79d6ba7721125d8b90720f7a49b90720ea9d539071f12dcab8f71ef8dca38f71ee9e2738f720e3dc83aa⟩,
⟨69,5,[w 291,w 22,w 23,w 28,w 25,w 5],hints 0xf79d94267bce9e4abaf74ee9def3ad74ee3e25b9571ee3df1b9471ee3dd3c4e71f125d9390720f7a54390720ea9d539071ee41c83aa7daeca493de924f7a4aba792ae9d5338f6f2e3e26390⟩,
⟨69,5,[w 831,w 22,w 23,w 28,w 25,w 5],hints 0xf79d93e77bce9df6baf74ee9def3ad74efb5d93ca794f7a08bde824f0634ba7721131cb390720f7a29390720ea9d5390754e41c83aa7daec9f6bb27bd045ef41197ee9dc7b8f720ea9c83aa⟩,
⟨69,5,[w 182,w 22,w 23,w 28,w 25,w 5],hints 0xf79d93e77bcec9f6bb286f045ef3e17c2e3e25b9571ee3df1b9471ef065fb8f721131cb390720f7a29390720ea9d539071ee41c83aa764fb5d93ed822f7a08bde74ee9e34b8f754e41d5390⟩,
⟨69,5,[w 22,w 196,w 23,w 28,w 25,w 5],hints 0xf79d94187bce9e4abaf74ee9def3ad74ee3dd939571ef8dca38f71ee9e5fb8f7daeca5f3de97cf7a5fba797ee9e25b8f72113226390720f7a29390720ea9d539071ee41c83aa72113226390⟩,
⟨69,5,[w 22,w 23,w 28,w 25,w 5,w 642],hints 0xec9d94117bcf7a08bde924f9def3a792b255d3ba77db0ddd3ba77bceb5d3b8f71efb625b957bd045ef411896e9e273a7754e41c83aa721131cb390720f7a29390720ea9d5390754e41c83aa⟩,
⟨69,4,[w 22,w 23,w 598,w 25,w 5],hints 0x7c2eca0c3e174f255d7ba774f04dd6ba789112e25bca7c2f81f0c1271ee3e273a772113226390720f862939074ee41c8414722e41c83aa⟩,
⟨69,5,[w 668,w 22,w 23,w 28,w 25,w 5],hints 0xf79d94187bce9e4abaf74ee9def3ad74f12225bb27bd045ef411896e9e273a772113226390720f7a29390720ea9d5390754e41c83aa7daec9ef4117bd045bbba7558e9dc7b8f720ea9c83aa⟩,
⟨69,4,[w 667,w 23,w 28,w 25,w 5],hints 0x7bd24df3bde74efb60d3a774ef79d6ba771f121f5b8f71ef8dca38f71ee9e4bb8f721131cb390720f7a29390720ea9d539071ee41c83aa⟩,
⟨69,5,[w 374,w 22,w 23,w 28,w 25,w 5],hints 0xf7a493e77bce9df6c3774ee9def3ad74f121f6b8f71ef8dca38f71ee9e5fb8f721131cb390720f7a29390720ea9d539071ee41c83aa764eca493de924f7a4aba792ae9e25b8f55ce41bcb90⟩,
⟨69,5,[w 666,w 22,w 23,w 28,w 25,w 5],hints 0xf79d93e77bd04df6bb282704209bde71f12dcab8f71ef8dca38f71f04e34b8f721131cb390720f7a29390720ea9d539071ee41c83aa764fb5d93ed822f79d3ba78d2e3e34b8f754e41d5390⟩,
⟨69,5,[w 183,w 22,w 23,w 28,w 25,w 5],hints 0x1045d9418822e9df6baf74f04208ba771f12dcab8f71ef8df1b8f71ee9e2738f721131cb39072104642b90720ea9d539071ee41c83aa7daec9f6bb27bcf7a09ba77c6e3df1b8f90ae4242b90⟩,
⟨69,5,[w 22,w 23,w 163,w 28,w 25,w 5],hints 0xf7a493e77bce9df6baf74ef79d6ba7764eca493de924f7a4aba771f12dcab8f71ef8dca38f71ee9e34b8f71f1a634b8f721131cb390720f7a29390720ea9d53907211aa3539071ee41c83aa⟩,
⟨69,5,[w 22,w 23,w 28,w 25,w 5,w 842],hints 0xfb5d93de823045ef3de765061ef3a774eeca4abaf822f7a08bde71f12e25b8f71f12e25b8f71ef8dca38f71f1a62738f720ea9d539072113226390720f7a29390720ea9d539071ee41c83aa⟩,
⟨69,4,[w 22,w 665,w 28,w 25,w 5],hints 0x7bd249f3bde920fb61bc37824f79f0be171f12dcab8f71ef8dca38f71ee9e2738f721131cb390720f7a29390720ea9c8b9071ee41c83e4⟩,
⟨69,5,[w 843,w 22,w 23,w 28,w 25,w 5],hints 0xf7a493e77bd2424abed822f7a08bde71f12dcab8f71ef8dca38f71f1a62738f721131cb390720f7a29390720ea9d539071ee41c83aa764eca08bde822f79d3ba76eee3d5a38f754e41d5390⟩,
⟨69,4,[w 22,w 23,w 606,w 28,w 5],hints 0x74f241d7ba77bcec9f3bde7bce9dd6ba771f12dcab8f71ee9e2738f71ef8dca38f721131cb390720ea9d5390720f7a49b9071ee41c83aa⟩,
⟨69,5,[w 231,w 22,w 23,w 28,w 25,w 5],hints 0xf79d94187bd241d93a774ef79d6ba771f12e25b8f71ef8dca38f71ee9e34b8f72113226390720f7a29390720ea9d539071ee41c83aa7daec95b3de6f0f7a4aba7896e3e25b8f898e4226390⟩,
⟨69,5,[w 22,w 23,w 28,w 167,w 25,w 5],hints 0xf79d93e77daeca493de74f255d7ba774ef79d6ba774f2564aba771f12dcab8f71ef8dca38f71f2124238f71ee9e2738f721131cb390720f7a42b9072121642b90720ea9d539071ee41c83aa⟩,
⟨69,5,[w 22,w 23,w 28,w 25,w 5,w 799],hints 0xec9d93de7bcfb6493e774f04e09ba774efb60d3a774f04e09ba771ef8df1b8f71f12e25b8f71ef8df1b8f71ee9e2738f721132263907211322639072121629390720ea9d539071ee41c83aa⟩,
⟨69,4,[w 787,w 23,w 28,w 25,w 5],hints 0x91eeca1342674f255d7ba774f051d63a771f12dcab8f71ef91c9b8f71ee9e2738f721131cb390720f7a29390720ea9d539071ee41c83aa⟩,
⟨69,5,[w 482,w 22,w 23,w 28,w 25,w 5],hints 0x123e493b274f255d7ba774f04e09ba771f12dcab8f71ef8df1b8f71ee9e2738f721131cb39072121629390720ea9d539071ee41c83aa7daec9ef3de826e9e09ba77c6e3df1b8f6ece415d390⟩,
⟨69,4,[w 22,w 23,w 664,w 25,w 5],hints 0x7bd23df3bde74efb5d7ba774ef79d6ba771f12dcab8f71ef8dca38f71ee9e4bb8f721131cb390720f7a36b90720ea9d539071ee41c83aa⟩,
⟨69,5,[w 308,w 22,w 23,w 28,w 25,w 5],hints 0x123df6bde74efb60d3a774ef79d6ba771f12e25b8f71ef8dca38f71ee9e2738f72113226390720f7a42b90720ea9d539071ee41c83aa764eca493de578e9dbc3a7896e3e25b8f898e4226390⟩,
⟨69,6,[w 22,w 23,w 28,w 25,w 5],hints 0x57af79f6bde577249d93b2573249f6be7570f79d93de56ee9dd93a756b255f6bed567255d93af564e9df6ba7562e9e08ba756104def3de6f104e08bad6f0e9def3a755ee3df6b8f55b12dd944b55712df6b95554e3dd938f6e2e3def38f6e2f8e08be36e2f8def3946e2e3e08b8f552e3e5fb8f5511a5d3ba76ef1a65fc4e6eee3dd3b8f54ee41d939054b131f6c4c547131d9396544e41f6b90542e4254390541215ef3de6ed216544526ece41ef3906e0e41d3b906e0eaa09baa6e0ea9d3baa6e0e4209b9053eea9c7b8f53ce41f1b906f2e41c7b906f2ea9f1baa⟩,
⟨70,6,[w 1,w 3,w 4,w 2,w 0,w 470,w 6],hints 0x25143f9450fdce43f764e71c2b857bd0fe21bde924f79ef49283ee71d1ba374f0fe20ba792ae9dd3c95738e9dd3c9574ef79d6ba771f22e1fb8fb34e3dc7c4b706e3dc7b9c71ef8dca38f71ee9e4bb8f72113226390898e41c844c738e41c840d720f7a29390720ea9d539071ee41c83aa⟩,
⟨70,6,[w 1,w 3,w 663,w 4,w 2,w 0,w 6],hints 0x1ce43f764e71ef43f886f7a0fb9c746e8dd3c3f882e9dce3a774f255d3bde75ae9dc143f6f70fdc2b857bd249ef492826e9e09ba77c712e25be3896e71cf39e7bcf8df1c127c6e9e273a771ee3df1c4b72113226390738e41c844c720f7a29390720f15d3b90898e41c83aa71ce41c83e3⟩
]
def nb22 : Array Node := #[
⟨70,5,[w 146,w 1,w 180,w 2,w 0,w 6],hints 0x1c3c3f764e1df0c3f886f85ed38771ae35d3c3f882e9dc3b8570f25dd3be375ae9dc844c898e41c3b90720f6dc83e18a0e41c7390720f8e5244b8970fdcf38770ce1e25be1908f85d3be371ee3dd5390⟩,
⟨70,6,[w 146,w 1,w 172,w 4,w 2,w 0,w 6],hints 0x1ce43f764e71ef43f886f7a0739c746e8dd3c3f882e9dce3a774f25dd3bde75ae9df1c3f7e6f8dc2b857bcf8df1c127c6e9d60ba772113226390738e41c840f720f7a28390720f15d3b9071ce41c83e394912e25c3f73ce79ce40e896f7a423de74f04dd3c1371ee3dd5390⟩,
⟨70,6,[w 5,w 146,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba77bceb5d3b85738e15ce3de7c6f8e093e374f25dd3b85720e41ebb907bd149c839078ae9dc838e720f8dce385738e16543de950f79d3c1374f04dc7b8f754e41d938587ef7a21bde87ee9e20ba7916f8e1fbe3898e422639087f28a5143f⟩,
⟨70,7,[w 146,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x385586e166ec3f87f3769ebb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b8570ae9dce38792ae15c3ba7822e9e09bde7bd04e08bad74ef79d3be387ef8e7e48b9173f21fc3f7c722df1b3e70ae15f1b9c738f8dc2b85584e71ce5417bcf79f1c117c6f8def3e367b046093e397ef8d9f3a774f42a5fc977c6e9dd3b9087ee422648b8991321fc4c72122dc844c70ae15c83d6720e41c2b90898f59ebb90950e4242bde7bd21654452720f79c839074ee41e2c1378af15d3ba772104dc837c6f8e39c837c720df1f1be3a7b28a5137b87f0fdbdca29454f61fc3f580e71ce36670ae155fb9c738d9dc2b856fd2a25433e7bcf79a04a8950df9ef3de67ce9dd3b7d82704dbeba774ecfa09c13a4edf1c7b7b7c6e3e84b7c754dedc8390⟩,
⟨70,6,[w 1,w 3,w 4,w 2,w 0,w 662,w 6],hints 0x25bc3f96f0fdeb43f7daf59c2b857bd0fe21bde924f79ef4927acf79ef49274f0fe20ba792ae9dd3c95858e9dd3bda74ef79d6ba771f12e25b8f896e3dc7c4b7ace3dc7c0e71ef8dca38f71ee9e2738f72122e1fb90b32e41c844c708e41c83d6720f7a49b90720ea9d539071ee41c83aa⟩,
⟨70,6,[w 1,w 661,w 3,w 4,w 2,w 0,w 6],hints 0x1eb43f7daf59ef43f886f79eb3de7bd249d3c3f882e9e163a774ef69d3bde75ae9dc7c4b896e3deb38f71f12dc7bfc728e3dc7ba789ce3dc143f6f70fdc2b85822f7a08bde74f255d3c9571f12dc7be3755132263aa898ea9d53d7754f7a293aa74eea9d541471ee39c7baa720e41d544c⟩,
⟨70,5,[w 21,w 3,w 4,w 206,w 0,w 6],hints 0x1c4c3f7dae25d543f886ea9c4b8571324dd3c3f882e9dd1b8971ae35d53a7754f85c7c4b896e3dc4b8f71ee95c738f71eea9c7ba789ae3e5c44c8990fdebb89710e25ef3aa720e42263a78d4e9df238f⟩,
⟨70,6,[w 21,w 176,w 3,w 4,w 2,w 0,w 6],hints 0x1eb43f7daf59ef43f886f79eb3de7bd24dd3c3f882e9e06ba774ef69d3bde75ae9dc7c4b896e3deb38f71f03dc7bfc728e3dc7ba789ae3dd543f772ea9c2b85754f7963baa74eea9d541471ee39c7baa9711322643f7aef5deb40d7bd045ef411898e9e353a77c6e3dc8390⟩,
⟨70,6,[w 5,w 21,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba77bceb5d3b8571ee3dcf38f7f8e51c7b8f74f139c7b85754e15eb3aa7bd24dd53a7754eaa0a38e71eea9eb3857ace15ef4117bd0465fba797ee9df1b8f720e41d938587ef7a21bde87ee9e20ba7896e3e25b8f916eaa1fbaa87f2de5bc3f⟩,
⟨70,7,[w 21,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x385592e166ec3f87f376adbb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b8570ae9dce38792ae15c3ba7822e9e09bde7bd04e08bad74ef79d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71cf38f7bce3dfe4117f8ff1ef39471f045c7b8f97ee3e34ba774f1a65fc4e71ee9dc7baa87eeaa7248b9173921fc3f75522dd533d70ae15d53d6754ea9c2b85590f59eb3aa950ea99ebde7bd43e54493754f79d553f74ee9dd5413754ea9d3baa67d04e0a37c6f8e39be38f71eea9be3aaab72de5bb7b87f0fdbdcb796f56e1fc3f58cf59eb36770ae1562bd67acd99c2b8567af79ef37e823045bf3de7bccf608c116fb2fe5fb3d74ee9d9fcbf97edf5d3ba7a12df1f1b7b71ee3e93b7c720dedd5390⟩,
⟨70,6,[w 539,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x1ce43f764e71ef43f886f7a0fb9c746e8e09c3f88304dce39b73925608bde7c2f85c7c4b896e3ddf38f71ee79c7be3728e3dc7c1389ce3dc844c898e41ce390721131c83de8a4e41c8413724e41c7b90720f91c143f6f70fdc2b857bd249ef492827255d3ba771f12dc7c4b721131c83aa⟩,
⟨70,6,[w 5,w 174,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae71c2c117bcf85f0b8571ee3dcf38f7c6e51c7b8f8271a5c7b85720e41ebb907bd149c8390826e49c7b90720f91ce385738e16543de950f79d3ba78d2e3e34b8f754e41d938587ef7a21bde87f04e2e413896e3e25b8f898e422639087f1722e43f⟩,
⟨70,7,[w 174,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x385598e166ec3f87f37686bb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4c138b904e4ac3f87f2562e45c8270fe09c95738e7209b8570b04dce39c92ae15c2b3d82304609bde7bd04e08be1a84f79f0b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71cf38f7bce3df1c117c6f8def39471f045c7b8f97ee3e34c138271a65fc6971f04dc7b9087ee422648b8991321fc4c72122dc844c70ae15c83d6720e41c2b90898f59ebb90950e4242bde7bd21654452720f79c83906fae41bec13826df5beb9267ce3dc7b907c6e41c838f721571f1be4a1b1722e37b87f0fdbdc5c8b94361fc3f596e71ce33e70ae15b639c738d9dc2b856fd2a25433e7bcf79a04a8950df9ef3deac0df5d3b7b826e9dbe4698d2cf9c7b8f67d1a634b7c71ee3ea037d754dedc8390⟩,
⟨70,5,[w 395,w 1,w 3,w 4,w 2,w 0],hints 0x1eb385712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba789ce3dc2b90720f5dc83de926e41c83aa754e41c7b90720ea9d938587ef7a21bde87ee9e20ba7896e3e25b8f898e421fb90⟩,
⟨70,6,[w 748,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x1eb43f7daf59ef43f886f79eb3de7bd249d3c3f882e9e053a774ef59d3bde75ae9dc7c4b896e3deb38f71f12dc7be3728e3dc7ba789ce3dc846a87ee41c2390720f59c83de926e41c83aa754e41c7b90720eaa1fb7b87eb39c2b85924f7a493de92ae9e55ba7896e3e25b8f898e4235390⟩,
⟨70,5,[w 1,w 3,w 4,w 2,w 0,w 651],hints 0x1c2b858f2f79ef443830f79ef3b28b8e9dd3c4175ee9dd3c9074ef79d6ba787ee3dc7c8d72ae3dc7c4b71ef8dca38f71ee9e2738f898e41c848c762e41c8449720f7a49b90720ea9d539071ee41c83aa⟩,
⟨70,6,[w 1,w 3,w 4,w 659,w 2,w 0],hints 0x924f59eb3de70ae15ef3d6713249c2b8987f3761face70ae15684dd7650fdc2b8587f24a1fc797bcf7a3cc928870fdef3de956e71ce3a770ae15d3b9c70f2adc2b8774f045d3c137bcf7a09c1175ae9def3a774f171d3cab87f0fe55c5c882e9e1fba7896e15c2b8f738e3dc7b8571f12dce39e71ef79c7be3822f8df1bde728e3e08b8f71f0fdc7c4b91712e25c3f896e3e45b8f71ecfdc7c6974ee9e34d8989ce3dd3b8f8d4e15c2b907ace41c83857211a9eb3d77212a1c833d7bcf7acc4a8926e41ef3907210fdc846a9171323543f87ee4245b90720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,5,[w 1,w 3,w 4,w 396,w 2,w 0],hints 0x7ace15c4b8970af59c2bd6822f7a08bde738e15c3b8774ef79d6ba7826e9dd3c3f70ae3dc7b9e71ef8dca38f7c6e3dc7be371ee9e2738f70aea9c2bd6754f7a213aa720e41d544c74eea9d539271ef15c7baa⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 293,w 2,w 0],hints 0x3d670ae25c4b857ace15eb4117bd045ef39c70ae1dc3ba77bceb5d3c1374ee15c7b8f73ce3df1b9471ef8dc7b8f7c6e3dd3c4e71ee15d53857acea9ef493754e41c83a7754e49c7bc571eea9d938587ef7a21bde5a50fe1face87ee9e20ba7896e3e25b8f8d4eaa1fbaa⟩,
⟨70,7,[w 1,w 3,w 4,w 293,w 2,w 0,w 6],hints 0x3855a6e166ec3f87f37694bb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4d2987f0fdbdd296f6dee1fc3fa52cf568b3d70ae1567bd67acd9dc2b856d8f59eb33d823045bf3de7bcdfa08c1167af79ef3a78b8e9e55c3f87f2ae2e44174f0fdd3cab738e71d3b8570ae9dce387956e15c3ba7822e9e11bde7bd08e08bad74ef79d3b7da8104dd3b7b74ee3e1fb8f89722e25c4b87f12dc7c8b71f12dc2b8571ee71c7b8f70ae3e25b9c73ce3def38f7c7045f1be37bce51c7c1171ef8dbe3e371ecf5c7b8f6f8e3df1b3f7c6e3d9fb8f8d2e9dd3c69a51139c7ba771eeaa1fbaa8d522e3546a87f0fdd548b7551a9c2b85754f59d53aa70ae16353d67aceaa543aa67af79ef56595124dd53de754df6b0390754dedc837d74ee9dd537d754df5beb92754e3dc7bc57c6f15e2b8f71eea9f1baa⟩,
⟨70,6,[w 5,w 258,w 1,w 3,w 4,w 2,w 0],hints 0x3d670af79c2b9c70ae1dc3ba77bcf85d3b8571ee3dcf38f7c6f8dc7b8f74f139c7b857ace15ebbf990af79d3c1374f051c7be371ef91c2bd670af5a543de74f04dd3c1371ef8dc7be3720e41d938587ef7a3cbde87ee9e20ba7896e3e25b8f90b0fe1fc8c8f30fe1fc79⟩,
⟨70,7,[w 258,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3855aae166ec3f87f376a53b270b0fdc2bde8f2f7a4943f87f24a3cc797bd0fdef4927acf59ef38570af79eb3de924e15c2ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b8570ae9dce38792ae15c3ba7822e9e09bde7bd04e08be174ef79d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71cf38f7bce3df1c117c6f8def3e371f045c7b8f97ee3e34ba774f1a65fc4e71ee9dc7d4a87f0fe42c8b90b2161fc3fa9522e4648570ae15a03d67accf5c2b8590af59ebb7e6fcfe642b7e90adf9ef3de90ae9dd3d4482704d9eba774f21609c1467ae3dc7c857c6f8e42b8f71f4a9f1be4a950fe1fb7b8f31e5bdc3f87f52a3cc7967ae15c2b667acf599eb8570ad9deb3d6a5cdfa5437b7bcf799eba774edf609c136fae9dd3b3e82704dbe38f71ecf9f1be367ae3dc7b7c7c6f8e8ab7e720dee42b90⟩,
⟨70,6,[w 5,w 68,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba7826eb5d3b8571ee3dcf38f7c6e51c7b8f74f139c7b85720e41eb3f9950e41c83aa754e41c7b90720ea9eb3857ace15ef3de826e9e09ba77c6e3df1b8f90ae41d938587f1e621c4387ee9e20ba7896e3e25b8f898e422639087f22e45c3f⟩,
⟨70,7,[w 68,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3855aee166ec3f87f376b4bb270b0fdc2d698f31e65443f87f2a23cc43ad30fe21ca87acf599eb8570ad01eb389950e15c4ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b8570ae9dce38792ae15c3ba7950e9e09b4082704e543ad74f589d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71cf38fac2e3df1ca87c6f8da039471f2a1c7b8f97ee3e34ba774f1a65fc4e71ee9dc7b9087ee422648b8991321fc4c72122dc844c70ae15c83d6720e41c2b90898f59eb37e6fcfe5bf4a8950e41bf390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baaad322e45b7b87f0fdbdc8b9175a61fc3f680f59eb36770ae15a03d67acd99c2b85a2adf9ef37b950f79bec13826cf5d3ba767f04e09b7d74ee9d9fbe37c6df1c7b8f6f8f8df1b3d71ee3e9737e90adedc8390⟩,
⟨70,5,[w 5,w 1,w 3,w 4,w 206,w 0],hints 0x1c4b85713249d1b8971ae3608ba774ef85c4b8f71ee95ef38f71f049c7ba789ce3dc4b88712f5dc83908a4f79d3bac74f051c7b9371ef91f6b8987ef7a21bde87ee9e20ba7896e3e25b8f8990fe2648c⟩,
⟨70,6,[w 1,w 3,w 4,w 206,w 0,w 6],hints 0x712b65c4cf687f0fe7b5947dae261fb897bd1e5ef49287f0fe49479886f7a1fbde924e25c4bde67ae15ef38971324a9b49274f171d3c9587f0fe4ac5c882e9e1fba792ae8dd1ba7712e25d3ba371b255c4b8d68104608ba77bce9dd3c1174ed01ef3e171f0fdc7c4b91712e25c3f896e3e45b8f896e25c4b8f746e3dc7b8971f12dd1ba5896f79ef38f822e3dc7bde71f12e08c1271f2fdc7c6974ee9e34cbf89ce3dd3b8fb290fe1fc4c9171322643f89965245c8c898e25c4d367ace21b3b89713131eb3d78992a1c84857bce4242ca88a5131ef3de898e9dd3c6a826eb2353a774f13209c1458ee3dc7c4c7c6e4e2638f71f64df1be4⟩,
⟨70,6,[w 5,w 176,w 1,w 3,w 4,w 2,w 0],hints 0xf59ef3de925031d3ba77b4e9def3ad74ef59c7b8f81ce3df1b9471ee3dd3c4e71f131eb3d7898f7a293de74f04dd3c1371ef8dc7be370ae16bcbde5b2f79d3c1374f04dc7be371ef8dc83907daf5a1fbde886f7a1fba7882e9e25b8f896e3e2643f899232b9c3f⟩,
⟨70,7,[w 176,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3d65b6f5a7b43f87f3da90bed7ad0fdeb3de8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef33d7bcf79eb3de924cf6493a78b8e9e4ac3f87f2562e44174f0fdd3c95819031d3bd674ee9e063a792af59ed3a7822e9e09bde7bd04e08bad74ef79d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b7acf59c7c0c71ee3deb38f8970320738f7bce3df1c117c6f8def39471f045c7b8f97ee3e34ba774f1a65fc4e71ee9dc7d2187f0fe2648b8991321fc4ca4322e4644c6cf131b3bd67acd9db3bd78992a2264857bcf7a42ca88a5131ef3de898e9dd3c6a82704e353a774f13209c13590e3dc7c4c7c6f8e2638f71f5a9f1be3a42d9dc137b87f0fdbdd216f74861fc3fae6d9dc2b7b7ace15bf3676fcd9def3de680d9d6d37e7bcf799f3a774edf609c136fae9dd3b6782704dbe38f71ed9df1be367ce3dc7b7c7c6f8eabb67720dee26390⟩,
⟨70,5,[w 5,w 1,w 375,w 4,w 2,w 0],hints 0x1fab85712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba789ce3dc2b90720f5dc83de926e41c83aa754e41c7b90720ea9d938587ef7a21bde87ee9e20ba7896e3e25b8f91ae421fb90⟩,
⟨70,6,[w 1,w 375,w 4,w 2,w 0,w 6],hints 0x70ab75c2cdd87f0fe6ed85764e161fb857bd1e5ef49487f0fe4a479886f7a1fbde928fd5fabde70ae15ef3f5713251c2b8974f171d3c9787f0fe4bc5c882e9e1fba792ee71ce3a770ae15d3b9c70f25dc2b8774f045d3c137bcf7a09c1175ae9def3a771f0fdc7c4b91b12e25c3f896e3e46b8f896e15c2b8f738e3dc7b8571f12dce39e71ef79c7be3822f8df1bde728e3e08b8f71ecfdc7c6974ee9e34b3f89ce3dd3b8f7210fdc84d291b2366943f87ee4246b90a2ce15c2b9081ce41c8385720d9e073d77212a1c833d7bcf7acb4a8926e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 2,w 0,w 347],hints 0x3d670b249ef3de924fd5c2b89713255d3ba792ae71c2b8770ee9def3ad74f5ddc7b8f5bae15c7b8f73ce3df1b9471ee3dd3c4e71f131c8385720f5dc83de950e41c83aa754e41c7b90720eaa45c3f87f22dd938587ef7a21bde87ee9e20ba7896e3e25b8f916e421fb90⟩,
⟨70,7,[w 1,w 3,w 4,w 2,w 0,w 347,w 6],hints 0x53787f0fdbdc8b916dee1fc3fa6f22e45b855bee166ec3f87f3769bbb270b0fdc2b67aaef59c2b7b70af7a3cbde9250fe1fc928f310def43f7bd249bf4927bcd9def3de6fcf7a4933d925249fabf57bce15c2bde7eae2649385712e9e2e3a792b0fe1fc958b9105d3c3f74f2559fc9574edf5d3ba76cee9e4ab7d92b255ce39c74ee15c2ba7738e1e4ab8570ee9e08ba7826f79ef413822eb5d3bde74ee3e1fb8f89722e25c4b87f12dc7c8b71ed9dbe37c71ed9dc7b8f6f8e3db3b3f5bd12dc2b8571ee71c7b8f70ae3e25b9c73ce3def38f7c7045f1be37bce51c7c1171ee3e5fb8f8d2e9dd3c6997f139c7ba771ee421fb909a522e45cd287f0fdc848b720d9eb9c4c720dedc836770ae15c8367720d9db3bd77212a1c833d7bcf7aab4a8950e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩
]
def nb23 : Array Node := #[
⟨70,6,[w 297,w 5,w 1,w 3,w 4,w 2,w 0],hints 0x3d67bcf7a4940c74ee9ded3a77bceb5d3bd671ee3e0738f7c6e51c7b8f74f139c7b84720f59c83de950e41c83aa754e41c7b90720ea9f6bd687ef7a21bde87ee9e20ba7896e3e25b8f916e421fb9070ae16543de950f7a55ba7956e9e25b8f896e3e2639087f22e1fc8b⟩,
⟨70,7,[w 297,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3d65c2f5a7b43f87f3daabbed7ad0fdeb3de8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef33d7bcf79eb3de924cf6493a78b8e9e4ac3f87f2562e44174f0fdd3c95819031d3bd674ee9e063a792af59ed3a7822e9e09bde7bd04e08bad74ef79d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b7acf59c7c0c71ee3deb38f8970320738f7bce3df1c117c6f8def39471f045c7b8f97ee3e34ba774f1a65fc4e71ee9dc7b9087ee426948b91734a1fc3f72122dc835f67ae11c8367720d9deb3d67212a1c83407bcf7a9b4a8950e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baaaaf0fe1fb7b91722dbdc3f87f55e45c8ba6ed9dc2b7b7ace15bf4a8950d99ef3de6812a25437e7bcf79b64ab956df5d3ba76fb2ae55b3e74ee9dbe44b896d99c7b8f67d12e25b7c71ee3e90b67898dedc8390⟩,
⟨70,6,[w 5,w 368,w 1,w 3,w 4,w 2,w 0],hints 0xfd5c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c4e71ee11c2c4c898f7a293de74f04dd3c1371ef8dc7be37ace15ef4927bd24a09ba7826e9df1b8f7c6e3dc8390764e161fbde886f7a1fba7882e9e25b8f896e3e2643f89923290c3f⟩,
⟨70,7,[w 368,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3855c6e166ec3f87f376b9bb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927eafd5ef38570af79fab89924e15c4ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b8570ae9dce38792ae15c3ba7822e9e09bde7bd04e08bad74ef79d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71cf38f7bce3df1c117c6f8def39471f045c7b8f97ee3e34ba774f1a65fc4e71ee9dc7d7387f0fe2648b8991321fc4cae722e4635f67ae11b3b8570b131b3c4c8992a2264857bcf7a42ca88a5131ef3de898e9dd3c6a82704e353a774f13209c1367ae3dc7c4c7c6f8e2638f71f459f1be3ae6cf5c137b87f0fdbdd736f75ce1fc3fa42d9deb37b70ae159ebde7bcdfa494926fcf79ef366925249bec13826cf5d3ba76d904e09b7d74ee9d9fbe37c6df1c7b8f6f8f8df1b6671ee3e9bb67720dee26390⟩,
⟨70,6,[w 5,w 370,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae9dc2ba77bceb5d3b85738e15cf3de822f7a093c18d2e9dc2b90720f5dc83de8a4e41c83aa754e41d5390720ea9c2b9c70ae71ef4117bd0465fba771ee3dc83aa720ea9d938587ef7a21bde87ee9e2e3a78d30fe1fc8d898e42263908b90fe1fc5c⟩,
⟨70,7,[w 370,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3855cae166ec3f87f376a1bb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4ba78b8e9e4ac3f87f2562e45c74f0fdd3c95738e71d3b8570ae9dce3a792ae15c2ba7822e9e09bde7bd04e08bad74ef79d3d4387f0fe34c8b8d31a61fc3fa8722e46c6970ae159fb9c738cf9c2b858d2e71cf4697bcf7ab3c11822cf9ef3de8d30460937f6fef0634b7f8d2dfdd3ba77210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b907551a5d539067ce41c8469720eaa9f3aaa870fe1fb7b8b9171bdc3f87f50e2e45c67ce15c2b68738e719f38570ad99ce39c67af79ef380823045c03de7bccf608c11a58dfe5fb7b74ee9e8837f71edee34b8f6f8e41c833d754ea99eb90720df1d53aa⟩,
⟨70,6,[w 5,w 67,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3c117bcf85f0b8571ee3dce38f7c6e51c7bc197ee3dc2b90720f5dc83de8a4e41c83aa754e41c7b90720ea9ce385738e1608bde822f79d3ba78d2e3dd5390754e41d938587ef7a21bde87f17220c41896e3e25b8f898e422639087f22e45c3f⟩,
⟨70,7,[w 67,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3855cee166ec3f87f376b1bb270b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4d638b91725fc3f87f2fe2e441ac70fe20cbf738e719f38570acfdce38797ee15c3b3f8230465fbde7bd2fe08be1a5af79f0b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71ce38f7bce3df1c117c6f8def39471f045c7b7f6fef05bfcbf97ee3dbfb8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef390721575c83aa97eea9d533f754e425fb90754e3dc7b907c6e41c838f720ea9f1baaac722e45b7b87f0fdbdc8b91758e1fc3f67ee71ce36670ae159fb9c738da1c2b8570104608b3e7bcf799fc11822e01ef3dea20dfdd3b7b97ee9e9637f8d2dedc7b8f67eea9d537c720e41be3aa754cf9c8390⟩,
⟨70,6,[w 445,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x1eb43f7daf5a08c3f887045eb3d27ad249d3c3f882e9e163a774ef69d3c1375ae9dc7c4b896e3deb38f71f12dc7c11728e3dc7ba789ce3dc844c898e41fab90720f5dc84118a4e41c83aa754e41c7b90720ea9c143f6f70fdc2b85823249ef3de74f255d3c9571f12dc7be3721131c844c⟩,
⟨70,6,[w 5,w 1,w 171,w 3,w 4,w 2,w 0],hints 0x3d670ae8dc2b9c70ae1dc3ba7826eb5d3b8571ee3dcf38f822e51c7ba789ce3deb3857ace15ef3de97ee9e5fba77c6e3dc2b90720f5dc841190ae41c83aa754e41c7b90720ea9c848590ae41d938587f0463cc1187ee9e20ba7896e3e25b8f87f1e63cc3f898e4226390⟩,
⟨70,7,[w 1,w 171,w 3,w 4,w 2,w 0,w 6],hints 0x3855d4e166ec3f87f3768cbb270b0fdc2c118f30464943f87f24a3cc798230fe08c927acf5a08b8570b045eb3a3924e15c2ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b8570ae9dce38792ae15c3ba7822e9e09b3e82704e08bad74f445d3b8f87ee3e25c8b89712e1fc4b71f22dc7c4b70ae15c7b9c71ee3dc2b8f896e71cf38f700e3dc0411822e01c039471f2fdc7c6974ee9e34cbf89ce3dd3b8fa331e63cb7b87f0fdbdc798f34661fc3f5d2f59eb33d70ae15b33d67acd99c2b85ad6e01ef37b822f79bfcbf97ecf5d3ba767f2fe5fb7f74ee9ea73807c6dedc7b8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c848582304642ca890ae4208b90720e9dc83aa826ea9d53a7754e4209b90754e3dc7b9067ae41c838f720eaa873aa720cf5c84856f921642b3d90ae41be390⟩,
⟨70,5,[w 438,w 1,w 3,w 4,w 2,w 0],hints 0x1eb385712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba792ee3dc2b90720f5dc83de8a4e41c83aa754e41c7b90720ea9f6b8587ef7a21bde87ee9e20ba7896e3e1fb8f898e4226390⟩,
⟨70,6,[w 394,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x1ce43f764e71ef43f886f7a04b9c7bce71d3c3f882e9dce3a774f255d3bde75ae9dc7c8487ee3dc1b8f71ee71c7be3728e3dc7ba792ee3dc844c898e41ce390721131c83de8a4e41c83aa754e41c7b90720eaa1fb7b87ebb1c2b85924f7a5f3de92ae9e4aba7896e3e4238f898e4226390⟩,
⟨70,5,[w 1,w 3,w 4,w 2,w 0,w 658],hints 0x1c2b858f2f79ef4437cef79ef48f8b8e9dd3c41834e9dd3bed74ef79d6ba7896e3dc7c8d7d6e3dc7c4871ef8dca38f71ee9e4bb8f87ee41c848c72ce41c844c720f7a29390720ea9d539071ee41c83aa⟩,
⟨70,6,[w 1,w 3,w 4,w 2,w 571,w 0],hints 0x87f3da1faec70ae15774f67db0fdc2b8597cf59eb3de70ae15ef3d67132f9c2b897bd1e5ef4be87f0fe5f479886f7a1fbde92ae71ce3a770ae15d3b9c70f255c2b8774f171d3c9587f0fe4ac5c882e9e1fba774f045d3c137bcf7a09c1175ae9def3a7908e15c2b8f738e3dc7b8571f211ce39e71f0fdc7c8491712e4243f87ee3e45b8f71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7b3e74ee9ecbcbf92ee3dd3b8f898e15c2b907ace41c8385721131eb3d77210fdc844c9171322643f898e4245b90720d01c84857bcf7a42d8a8a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,5,[w 1,w 3,w 4,w 2,w 437,w 0],hints 0x70ae71c2b9c7ace15c4b89822f79ef43f738e15c3b8774f04e09ba774ef79f0ba770ae71c2b9c71ee3df1c4b7bcf8dca3947c6e9e203a770ae41c83d7754e41c83aa720f7a29390720ea9d5390754e41c83aa⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 2,w 384,w 0],hints 0x385738e15ce3d670ae25c4c117bce71c2b8770ee9e09c1374ee9def3e174ee15ce385738e3dc7bde7c6e51f1ba792ee9dc2b90720f5dd5390720ea9c83de8a4e41c83aa754e41d5390720ea9d93855e10fe1faec87ef7a21bde87ee9e20ba7908f8e1fbe3898e4226390⟩,
⟨70,7,[w 1,w 3,w 4,w 2,w 384,w 0,w 6],hints 0x3855e2e166ec3f87f376983b270b0fdc2d3087f0fdbdd306f6dee1fc3fa60cf977b3e70ae1576b9c738d99c2b856cce71ce3de8f2f7a5f43f87f2fa3cc437bd0fdef4be7acf59ef38570af79eb38997ce15c4b80a9d045ef37b7bce9e2e3a792b0fe1fc958b9105d3c3f74f255ce39c74ee15c2ba7738e1e4ab8570ee9dbfba7826cfa09c136ff04dd3b3e74ee9e17ba7826f79ef41385ef85d3bde74ef8e1fbe390922e4248487f0fdf1c8b7c7211c2b857c6e71ce3e370ae164239c738e02b5b8f7c6dedc7b807bcf79f1b807c6e01c03947c72fdf1b3e74ee9ea34bf92ef8dd3ba77210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d7754df1d539067ce41c837c720ea9a03aa720d01c84857bcf7a42d2b8a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754ff1d53907c6e41c83fc720ea9f1baa⟩,
⟨70,5,[w 5,w 1,w 3,w 180,w 2,w 0],hints 0x1ed38771ae35c3b8570f255d3c1375ae9dc3b8670ee79f0be07c3049c7b8f89ce9dc3b90720f6dc83e18a4e41d3b90721051c8b90720ea9d938787ef8621be187ee9e20ba78970fe25c8d898e4226390⟩,
⟨70,6,[w 1,w 3,w 180,w 2,w 0,w 6],hints 0x70ebcdc3cdd87f0fe6ed92764e1e1fb877c31e5f0c9287f0fe49479886f861fbe1924f69ed3e170ee1df0bda71b249c3b8d74f171d3c9587f0fe4ac5c882e9e1fba792ae1dc3ba767ce15d3b8770f25698c9574ef85d3c1367f04e09be175ae9d9fba7b250fe1fc4b91712e25c3f89764a45c8d896e1dc3d31738e19b338770f12dce39e896f85f0c84822f82423e17c312e08c128972fdc7c6974ee3e34cbf89d12dd3ba77210fdc844c9171322643f898e4245b90898e1dc3b907b4e41c8387721131ed3db7212a1c84857c2f8642ca88a4e41f0b90898e9dd3b90826e41c83a772113209c1475512dc8b90582e41c844b720eaac7baa⟩,
⟨70,6,[w 5,w 1,w 172,w 3,w 4,w 2,w 0],hints 0x1031ce3a3746e71d3ba792ae9def3ad74f12dce39e7bd045ef411896e9e273a770ae15ef4117bd046bd3a75e6e9dc7b8f738e41c840d720f7a29390720ea9d5390754e41c83aa754e41c83aa764e721fbde886f7a1fba7882e9e25c3f897236ba43f898e4226390⟩,
⟨70,7,[w 1,w 172,w 3,w 4,w 2,w 0,w 6],hints 0x39c5eae726ec3f87f376913b27390fdce3de8f2f7a4943f87f24a3cc437bd0fdef492819031ef39c738f7a063a3924e71d1ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b3e74ee9dce3a792acfa4aba7822e9e09bde7bd04e08bad74ef79d3d2287f0fe25c8b89712e1fc4ba4522e46c4b6cd12db339c738d99b339e896f79ef484823046423de7bd12e08c118972fe25c6974ee9e34cbf89d12dd3ba7a44d99c137b87f0fdbdd226f748a1fc3fae8d99c2b7b738e159ebde7bce0208c11700f79ef366823045bfb666fed99d3ba767ed997a37f74ee9eac36671edee25b8f7210fdc844c9171322643f898e4245b90898e71ce390818e41c839c7211320640d7212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b9075512dd5390584e41c844b720eaa8b3aa754d99d53906f8e41c833d720ea9be3aa⟩,
⟨70,5,[w 5,w 256,w 3,w 4,w 2,w 0],hints 0x1eb385712e25df38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba792ee3dc2b90720f5dc83de8a4e41c83aa754e41c7b90720ea9f6b8587ef7a21bde87ee9e20ba7918e3e1fb8f898e4226390⟩,
⟨70,6,[w 256,w 3,w 4,w 2,w 0,w 6],hints 0x70abddc2cf687f0fe7b5837dae161fb857bd1e5ef49387f0fe49c79886f7a1fbde926f59eb3de70ae15ef3d671324dc2b8974f171d3c9687f0fe4b45c882e9e1fba792cef9df3a770ae15d3bbe70f259c2b8774f045d3c137bcf7a09c1175ae9def3a771f0fdc7cd191923268c3f87ee3e4638fad4e15c2b8f81ae3dc7b8571ed9a06b9e71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7b3e74ee9ecacbf92ee3dd3b8f7210fdc844c9191322643f898e4246390898e15c2b907ace41c8385721131eb3d7720d01c84857bcf7a42b408a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 2,w 0,w 341],hints 0x39c70b249ef3de924f59c2b89713255d3ba792aef9c2b8770ee9def3ad74f12dc7b8571ee79c7be3728e3dc7ba797ee3ebbb90720bddc2b90720f5dc83de8a4e41c83aa754e41c7b90720eaa45c3f87f22df6b8587ef7a21bde87ee9e20ba7916e3e1fb8f898e4226390⟩,
⟨70,7,[w 1,w 3,w 4,w 2,w 0,w 341,w 6],hints 0x53887f0fdbdc8b916dee1fc3fa7122e45b855f2e167b43f87f3da9c3ed70b0fdc2b66ab0e71c2b7b70af7a3cbde9250fe1fc928f310def43f7bd249a04927bce01ef3de6ccf7a49380925249eb3d67bce15c2bde7ace2649385712e9e2e3a792b0fe1fc958b9105d3c3f74f255bfc9574ed99d3ba76fee9e4ab3e92b255df3be74ee15c2ba777ce1e4ab8570ee9e08ba7826f79ef413822eb5d3bde74ee3e1fb8f9a322e45cd187f0fdc7c8b71ed9aba44b71ededc7b6670ae15c7b6671ed99b339e71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7b3e74ee9ea7cbf97ee3dd3b8f7210fdc844c9171322643f898e4245b906ccdf1be3906cce41c837c720d99a02f8898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 377,w 5,w 1,w 3,w 4,w 2,w 0],hints 0x40c738e8dd1b9c74ee9e4aba77bceb5d3b8371ee71c7be3728e3dc7ba797ee3dce390721035c83de8a4e41c83aa754e41c7b90720ea9d939c87ef7a21bde87ee9e20ba7916e3e1fb8f898e422639070ae165f3de97cf7a5fba797ee9e25b8f898e422639087f22e1fc8b⟩,
⟨70,7,[w 377,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x39c5f6e726ec3f87f376ac3b27390fdce3de8f2f7a4943f87f24a3cc437bd0fdef492819031ef39c738f7a063a3924e71d1ba78b8e9e4ac3f87f2562e44174f0fdd3c95738e71d3b3e74ee9dce3a792acfa4aba7822e9e09bde7bd04e08bad74ef79d3b8f87ee3e68c8b9173461fc3f71f22dc7b5c67ce0dc7b6671ed99ce39c71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7b3f74ee9e98cbf97ee3dd3b8f7210fdc844c9171322643f898e4245b90898e71ce390818e41c839c7211320640d7212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baaab10fe1fb7b91722dbdc3f87f56245c8ba70d99c2b7b738e15b34be97ce01ef3de7012fa5f33d7bcf79bfcbf97eda1d3ba767f2fe5fb7f74ee9e91366896dedc7b8f6f913226367720e419ec4c898df1c8390⟩,
⟨70,6,[w 5,w 216,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712ef9c2b8770ee9def3ad74ee0dc2c4b7bd045ef411896e9e273a770ae41c83d7720f7a29390720ea9d5390754e41c83aa738e1608bde822f79d3c9574f255c7b8f754e41d53907dae161fbde886f7a1fba7882e9e25c3f89723626390898e429143f⟩,
⟨70,7,[w 216,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3855fae167b43f87f3daba3ed70b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4ba78b8e9e4ac3f87f2562e44174f0fdd3c9577cef9d3b8570ae9ddf38792ae15c3ba7822e9e09bde7bd04e08bad74ef79d3d7487f0fe25c8b89712e1fc4bae922e46b5c67ce0db338570b12db344b896f79ef484823046423de7bd12e08c118972fe25c6974ee9e34cbf89d12dd3ba77210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b9075512dd539067ce41c844b720eaab53aaae8cf9c137b87f0fdbdd746f75d21fc3fa44d99ce37b70ae15c0411822cf9ef3de6cd04608b807bcf799f3a774edfe4ac956fee9dd3b6892b2569c36671edee25b8f680ea9d537c720e41be3aa754d9dc8390⟩,
⟨70,6,[w 1,w 3,w 4,w 2,w 0,w 734,w 6],hints 0x22e43f8b90fdce43f764e71c2b857bd0fe21bdeb38f79ef492812e71ef39c74f0fe2e3a792ae9dd3c95738e9dc3b8774ef79d6ba771f12e25b8f896e3dc7c4b77ce3dc7b9e71ef8dca38f71ee9e34b8f72113226390898e41c844c738e41c844c720f7a29390720ea9d539071ee41c83aa⟩,
⟨70,6,[w 1,w 3,w 4,w 2,w 649,w 0,w 6],hints 0x1ce43f764e71c143f6f70fdc2b857bd0fe21bde924e71d1ba3822f79ef4928270fe20c13738e6dce49592b04dd3ba7820f7a09bde71f12e25b8f77ce3dc7b9e896e3dc7c4b71ef8dca38f71f04e2738f72113226390738e41c844c754e41c83aa720f7a29390720ea9d539071ee41c83aa⟩
]
def nb24 : Array Node := #[
⟨70,5,[w 147,w 3,w 4,w 198,w 0,w 6],hints 0x1c4c43764e25c844c898e41c4b907211320a44388f051ce38971ae35d5390754e41c7c4b896e3dc4b8f71ee79c838f720ea9c7c148d2e3e30c438b910dd1b89738e25d5390754e41d3ba78d2e3e34b8f⟩,
⟨70,6,[w 147,w 1,w 3,w 4,w 168,w 0,w 6],hints 0x1c4c43764e25ef4437e0f79eb38982710e23c13738e25c6b8d820f7a09bde71f12e25b8f712e3dc7b9e71ef8dca38f71f04e34b8f72113226390712e41c844c720f7980b90720ea9d539071ee41c83aa8c310e2e443746e25ce389822f79d3ba78d2e3e34b8f754e41d5390⟩,
⟨70,6,[w 5,w 147,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae71c2c10826f79c2b8f71ee79c7be3728e3dc7c138d2e3dc2b90720f5dc83de8a4e41c83aa754e41c7b90720ea9ce385738e1608bde74ee9e34b8f8d2e3dd5390754e41d938587ef7a21bde87f04e2e413896e3e25b8f898e422639087f1722e43f⟩,
⟨70,7,[w 147,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x385606e166ec3f87f376aabb270b0fdc2bde8f2f7a7cc3f87f3e63cc437bd0fdef3407acf59ef38570af79eb389604e15c4c138b904e4ac3f87f2562e45c8270fe09c95738e7209b8570b04dce39c92ae15c2b8170304209b81826e05ef3de71f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f738e3dc7b8571f12dce39e71ef79c7be3a8ef8df1bde728e3d9f38f71f2fdc7c6982704e34cbf8d2e3e09b8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d7720d01c84857bcf7a42d458a4e41ef39072108dc83aa826ea9d5423754e4209b90754e3dc7b907c6e41c838f720ea9f1baaaab1722e37b87f0fdbdc5c8b95561fc3f600e71ce36670ae157fb9c738da1c2b85a6ae0608b7b7bcf7a8fb8174edee09ba76ff1a634b3e71ee3d9f4698d2dfdc7b8f680ea9d537d720e41bebaa754cf9c8390⟩,
⟨70,6,[w 1,w 3,w 4,w 2,w 0,w 660,w 6],hints 0x23cc3f8f30fdeb43f7daf59c2b857bd0fe30bde924f79ef4927acf79c4b8974f0fe20ba7b36e9dd3c95814e9dd3bd674ef79d6ba771f12e25b8f896e3dc7c4b7ace3dc7c4b71ef8dca38f71ee9e2738f72113226390898e41c844c7eae41c83d7720f7a42b90720ea9d539071ee41c83aa⟩,
⟨70,6,[w 1,w 3,w 4,w 465,w 2,w 0,w 6],hints 0x1eb43f7daf5a08c3f887045eb3d27ad249c143f6f70fdc2b85823249ef3de74f0fe20ba792ae9dd3bda74f04208ba7826e9dd3c9571f12e25b8f7ace3dc7c4b71ef8df1b8f7c6e3dc7be371ee9e2738f721132263907eae41c83d772104629390898e41c844c720ea9d539071ee41c83aa⟩,
⟨70,5,[w 20,w 1,w 199,w 2,w 0,w 6],hints 0x1c3c417dae1e0944188f049eb38771ae35c7c4b896e3dc3b8f71f12dc7be37c6e3dc844c898e41c3b90720f5dc841290ae41c7b90720f923dc418f3105ed3877ace1df0be17c6e3df1b8f90ae4242b90⟩,
⟨70,6,[w 20,w 1,w 3,w 203,w 2,w 0,w 6],hints 0x1c3c417dae1e08c4188f045eb38771ae35d3c4176ee9dce38774f04208ba771f12e25b8f70ee3dc7c4b71ef8df1b8f71ee9d83b8f7211322639070ee41c83d772104642b90720ea9d539071ee41c83aa8f71063cc417b4e1deb3877bcf7a09ba77c6e3df1b8f90ae4242b90⟩,
⟨70,6,[w 5,w 20,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae8dc2b9c70ae1dc3c10822e9dc2b8f71ee79c7be37c6e3dc7ba789ce3dc2b90720f5dc841190ae41c83aa754e41c7b90720ea9eb3857ace15ef3de826e9df1b8f7c6e3e42b9090ae41d938587f04630c1187ee9e20ba7896e3e25b8f898e422639087f1e63cc3f⟩,
⟨70,7,[w 20,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x385612e166ec3f87f376b8bb270b0fdc2c118f30464943f87f24a3cc618230fe08c927acf5a08b8570b045eb3a3924e15c2ba78b8e9e7143f87f38a2e44174f0fdd3b3f738e71d3b8570ae9dce387610e15c3b81703041c0c11822e9dc0ba771f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f738e3dc7b8571f12dce39e71f0bdc7be3822f8df1c2f7c6e3e08b8f71ecfdc7c6974ee9e34d6689ce3dd3b8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c848582304642ca890ae4208b90720e9dc83aaac8ea9d53a7754e419eb90754e3dc7b907c6e41c838f720ea9f1baaae31e63cb7b87f0fdbdc798f35c61fc3f60cf59eb36870ae1582bd67acd99c2b85a3ee05ef37b822f7a9ab81826dedd3ba767ef8df1b7f71ee3dbfbe37c6cf5c7b8f6fb21642b3d720e419ec8590adf5c8390⟩,
⟨70,5,[w 5,w 1,w 4,w 199,w 2,w 0],hints 0x1eb385712e25c2b8f71f12dc7be3728e3dcf38570ee1e093de7c2f85d3b8f89ce3dc2b90720f5dc83de8a4e41c7b90720f91c83aa722e41f6b8587ef7a21bde896e3e25b8f87f17220c41898e4226390⟩,
⟨70,6,[w 1,w 4,w 199,w 2,w 0,w 6],hints 0x70ac2dc2cf687f0fe7b5907dae161fb857bd1e5ef49287f0fe49479886f7a1fbde924f59eb3de70ae15ef3d6713249c2b8971f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f67ce3dc7b8571f12ea7c4b71ef79c7be3924f8df1bde728e3e4938fb211722e49587f0fe4ac5c8836421fc4192ae79cf54f70ae15b439e70f255c2b8760f04a094957bcf7a4ac127c3645ef3e192b1a5d3cbf71ee3e5fc6989d255c7b8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef39067ce3dc7b907c6e41c838f720cf9f1be47212adc83aa92aea9d54ab722e424ab90⟩,
⟨70,6,[w 5,w 1,w 3,w 203,w 4,w 2,w 0],hints 0xf59c2b89713255c2b87822f7a08bde738e1608bde822f79d3ba770ae3dc7c4b71ef8dca38f71f1a62738f71f5e985b8f70ae41c83d7720f7a29390720ea9d5390720ea9d539071ee41c83aa7dae161fbde886f7a1fc5c883106bac3f896e3e25b8f898e4226390⟩,
⟨70,7,[w 1,w 3,w 203,w 4,w 2,w 0,w 6],hints 0x38561ae167b43f87f3da91bed70b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4d238b91724ac3f87f2562e441a470fe20c956d1255b438570ada1b438761104608c957bcf7a4ac118235c9ef3dea46da1c137b87f0fdbdd236f748e1fc3faeada1ce37b70ae15c0c11822da1ef3de68104608b817bcf7aacb6874edee4aba771f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f67ce3dc7b8571f12d9f44b71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7c6992b1a634cbf89ce3e4ab8f71eda1c7b686fedfdb433e618e3dbfb8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef3907212adc83aa92aea9d54ab754e424ab90720df5c83aa680ea9d537d754e41b3b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,5,[w 5,w 1,w 3,w 4,w 221,w 0],hints 0x1eb389746e25cfb8970ee25d3bde75ae9dc4b8f71ee79c7be3728e3dc7ba789ce3dc4b90721035c83de926e41c83aa754e41c7b90720ea9d9389886f7a30bde886e9e20ba7896e3e25b8f898e4226390⟩,
⟨70,6,[w 1,w 3,w 4,w 221,w 0,w 6],hints 0x712c3dc4cdd88710e6ed88764e2621b897bd22def49288710e4948b8c2f7a21bde925031eb3de712e25ef40c747249c4b8974f171d3ce288710e7145c882e9e21ba7a40e71cfba7712e25d3b9c70eda1c4b8974f045d3c137bcf7a09c1175ae9def3a771f10dc7c4b91712e25c43896e3e45b8f896e25c4b8f738e3dc7b8971f12dce39e71ef79c7be3822f8df1bde728e3e08b8f71ecfdc7c6974ee9e34d8689ce3dd3b8f72110dc844c91713226443898e4245b90898e25c4b90818e41c83897211320640d7212a1c833d7bcf799eca8926e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 2,w 0,w 381],hints 0x38570b5f1ef3de61f031ce3a3747255d3b9c74ee1dd3bde75ae9e25b8f71f12ddf38f71ee79c7be3728e3dc7ba78d2e3e26390721131ce390721035c83de8a4e41c83aa754e41c7b90720eaa1fc5c8b90fdd939c87ef7a21bde87ee9e2e3a7896e3e25b8f898e4226390⟩,
⟨70,7,[w 1,w 3,w 4,w 2,w 0,w 381,w 6],hints 0x5398b9171bdc3f87edee2e45ca730fe1fb9c622e726ec3f87f3769cbb27390fdce368ab2e15ce37b70af7a3cbde9250fe1fc928f310def43f7bcda1c0b817bcda1ef3de702f79b433d62124a0640c7bce71ce3de818e8e4939c746e9e2e3a79c50fe1fce28b9171d3c3f74eda2bac9574ededd3b68738e71d3b6874eda1b438774f045d3c137bcf7a09c1175ae9def3a771f0fdc7c4b91712e25c3f896e3e45b8f896dfe25b8f6d0e3dc7b7f71f12d9fc4b896ef9df38f738e3dc7bbe71f12dce39e71ef79c7be3822f8df1bde728e3e08b8f71ecfdc7c6974ee9e34d318d2e3dd3b8f7210fdc844c9171322643f898e4245b90898cf6263906fae41c8367721131bec4c898e71ce390818e41c839c7211320640d7212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 211,w 5,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9b74ee15d3bde75ae9dc2b8f71f12dc7be3728e3dc7ba78d2e3dc2b90720f5dc83de8a4e41c83aa754e41c7b90720ea9f6b8587ef7a21bde87ee9e2e3a7896e3e25b8f898e4226390738e16493de924f7a4aba78d2e3e34b8f8d4e42353908b90fe2e43f⟩,
⟨70,7,[w 211,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x385626e167b43f87f3daacbed70b0fdc2bde8f2f7a4943f87f24a3cc437bd0fdef4927acf59ef38570af79eb389924e15c4ba78b8e9e7143f87f38a2e45c74f0fdd3b5a67ce6dd3b6874eda1c2b8574f045d3c137bcf7a09c1175ae9def3a771f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f67ce3dc7b8571f12d9f44b71ef79c7be3822f8df1bde728e3e08b8f71ecf9c7c6974ee9e34d4f8d2e3dd3b8f7210fdc844c9171322643f898e4245b90898e15c2b907ace41c8385721131eb3d77212a1c84857bcf7a42ca88a4e41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baaab31722e37b87f0fdbdc5c8b95661fc3fa72da1ce37b70ae15c0c92924d99ef3de68124a493817bcf7a91b6892adedd3ba76ff1a634b6671ee3d9f4698d2dfdc7b8f6d91aa3537d720e41bec6a8d4cf9c8390⟩,
⟨70,6,[w 5,w 304,w 1,w 3,w 4,w 2,w 0],hints 0x1031ce3a3746e6dce495822f7a08bde77ce3dc7b9e71ef8dca38f71f1a62738f738e41c840d720f7a29390720ea9d539071ee41c83aa70ae15ef4117bd045d3ba771f12dc7c4b720ea9c83aa764e721fbde886f7a1fc5c88310625b8f896e3e26390898e4291c3f⟩,
⟨70,7,[w 304,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x39c62ae726ec3f87f376babb27390fdce3de8f2f7a4943f87f24a3cc437bd0fdef492819031ef39c738f7a063a3924e71d1d758b91724ac3f87f2562e441aeb0fe20b5a67ce6db439c739255b449567f04608c957bcf7a4ac11823481ef3de71f0fdc7c4b91712e25c3f896e3e45b8f896ef9df38f738e3dc7bbe71f12dce39e71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7c6992b1a634cbf89ce3e4ab8f7210fdc844c9171322643f898e4245b90898e71ce390818e41c839c7211320640d7212a1c84857bcf7a42ca88a4e41ef3907212adc83aa92aea9d54ab754e424ab90754e3dc7b907c6e41c838f720ea9f1baaaeacfdc137b87f0fdbdd756f75d61fc3fa46da1c2b7b738e159ebde7bce0608c11702f79ef3668230469cb6874edee4aba767ee3dc7b7f89712dbfb8f71ed9a25c4b6fae41c833d754ea9b6390720df5d53aa⟩,
⟨70,5,[w 5,w 3,w 4,w 2,w 198,w 0],hints 0x1c2b90721131ebb85712e25ef3908a4e41ce38570ee1dd5390754e41d3c14758e9dc2b8f71ee79c838f720ea9c7be4726e3dc7ba789ce3dd9385898e422639087f1e621c4387ee9e20ba7896e3e25b8f⟩,
⟨70,6,[w 3,w 4,w 2,w 198,w 0,w 6],hints 0x70ac5dc2cdd87f0fe6ed8e764e161fb857210fdc844c9171322643f898e4245b90898e15c2b9067ae41c8385721132ab44cb1d1e63cc9287f0fe4947988763a1fc43924f5debd5670ae15b33d7713249c2b89925215ef4a8720e42544858a5249c839074f171d3c9587f0fe4ac5c882e9e1fba792ae71ce3a770ae15d3b9c70f255c2b8792aea9d53a7720e41d3baa755255c839074f249d3c146030520a492758e9ec6ba771f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f738e3dc7b8571f12dce39e67ae41c838f754e3dc7b90720cf5d53aa71f2f9c7be4924f91f24be726e3e4938f71f2fdc7c6974ee9e34cbf89ce3dd3b8f⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 168,w 2,w 0],hints 0x1249c2b897ace15ef3de738e15c3b8774f04e09ba774f04e09ba770ae3dc7b9e71ef8df1b8f71ef8df1b8f71ee9e2738f70ae41c844c721216293907215e58bb90720ea9d539071ee41c83aa764e161fc7988710ebb43f87ee9e20ba7896e3e25b8f898e4226390⟩,
⟨70,7,[w 1,w 3,w 4,w 168,w 2,w 0,w 6],hints 0x385632e166ec3f87f376923b270b0fdc2d248f31e64943f87f24a3cc43a490fe21c926cd249b338570ad99b3389a48d99c137b87f0fdbdd246f74921fc3faecd99eb37b70ae16ad3667bcdee493de74f171d3c9587f0fe4ac5c882e9e1fba792ae71ce3a770ae15d3b9c70f255c2b8774f249d3c1360504e09c92826e9e903a774ed99d3c1370304e09b3f826e9dc0ba771f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f738e3dc7b8571f12dce39e71f2f9c7be3924f8df1cbe7c6e3e4938f71ee01c7be367ef8df1b807c6e3db338f71f2fdc7c6974ee9e34cbf89ce3dd3b8f7210fdc844c9171322643f898e4245b90898e15c2b9067ae41c83857211319ec4c7212a1c848592521642ca88a4e4249390720d99c83666fcdf9b333d630e41bf390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,5,[w 5,w 1,w 3,w 388,w 2,w 0],hints 0x1eb387712e25ce38774ee1dd3bde75ae9dc3b8f71f039c7be3728e3dc7ba792ee3dc3b90720f5dc83de8dae41c83aa754e41c7b90720ea9f6b87882f7a21bde882e9e3dba7896e3e25b8f898e4226390⟩,
⟨70,6,[w 1,w 3,w 388,w 2,w 0,w 6],hints 0x70ec6dc3cf68831067b5877dae1e20b877bd1e5ef4f98831067cc79886f7a20bdeae4f59eb3de70ee1def3d6712d99c3b8974f22dd3c958831064ac8b8f6e9e20ba792b031ce3a770ee1dd3c0c74f255c3b8774f045d3c137bcf7a09c1175ae9def3a771f105c7c4b91712e25c41896e3e45b8f896e1dc3b8f818e3dc7b8771f12e0640e71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7b3e74ee9d9f4bf92ee3dd3b8f721105c844c91713226441898e4245b90898e1dc3b907ace41c8387721131eb3d7720d01c84857bcf7a42d848dae41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 2,w 0,w 363],hints 0x38570b249ef3d67bce26be3a774ec6e063a774ef69d3bde75ae9e25b8f71f12deb38f71f039c7be3728e3dc7ba789ce3e26390721131fab90720f5dc83de90ae41c83aa754e41c7b90720eaa1fc798f30fdf6bd687ef7a3cbde87ee9e20ba7896e3e25b8f898e4226390⟩,
⟨70,7,[w 1,w 3,w 4,w 2,w 0,w 363,w 6],hints 0x53a8f31e5bdc3f87edee3cc79a750fe1fbd663af5a7b43f87f3da9d3ed7ad0fdeb366ab4e15eb37b70af7a3cbde9f30fe1fcf98f31e5ef43f7bcd9abb4927bcdedef3667acf59ef3667bcd99b338974f171d3c9587f0fe4ac5c882e9e1fba76cce05c0ba76cce9dd3b8174ed999f31c92b032063a77ace9dd3c0c74f255eb3da74f045d3c137bcf7a09c1175ae9def3a771f0fdc7c4b91712e25c3f896e3e45b8f896cfa25b8f700e3dc7b6671f12dc044b896f59eb38f818e3dc7bd671f12e0640e71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7c6974ee9e34cbf89ce3dd3b8f7210fdc844c9171322643f898e4245b90898dfa263906cce41c837e721131a044c898fd5fab907ace41c83f5721131eb3d7720d01c84857bcf7a42d3690ae41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baa⟩,
⟨70,6,[w 337,w 5,w 1,w 3,w 4,w 2,w 0],hints 0x3d27bce15ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba789ce3dc2b90721131c83de90ae41c83aa754e41c7b90720ea9d938587ef7a3cbde87ee9e20ba7896e3e25b8f898e42263907ace16493de92ae9e4aba7908e3e4238f90ae4242b908f30fe3cc3f⟩,
⟨70,7,[w 337,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x38563ee166ec3f87f376ad3b270b0fdc2bde8f2f7a7cc3f87f3e63cc797bd0fdef36067af49ef3667bcd99c2b8574f171d3c9587f0fe4ac5c882e9e1fba792ae71ce3a770ae15d3b9c70f255c2b8774f045d3c137bcf7a09c1175ae9def3a771f0fdc7c4b91712e25c3f896e3e45b8f896e15c2b8f738e3dc7b8571f12dce39e71ef79c7be3822f8df1bde728e3e08b8f71f2fdc7c6974ee9e34cbf89ce3dd3b8f7210fdc844c9171322643f898e4245b90898e15c2b9067ae41c83857211319ec4c720cf5c84857bcf7a42d5690ae41ef390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baaab51e63cb7b87f0fdbdc798f356a1fc3fa74d99eb37b70ae1692366924dedef3de7032564ab6874ee9d9fc9592ae05d3ba76cd2124238071ee3dc0484908cf5c7b8f6fd21642b67720e419ec8590adf9c8390⟩
]
def nb25 : Array Node := #[
⟨70,6,[w 5,w 343,w 1,w 3,w 4,w 2,w 0],hints 0xf49eb492818e9dd3bda74f04e09ba77ace3dc7c0e71ef8df1b8f71ee9e2738f7eae41c83d772121629390720ea9d539071ee41c83aa70ae15ef3de74f04dd3c1371ef8dc7be3721131c844c7daf5a1fc7988710e1fba7882e9e25b8f896e3e26390898e429243f⟩,
⟨70,7,[w 343,w 1,w 3,w 4,w 2,w 0,w 6],hints 0x3d6642f5a7b43f87f3dabb3ed7ad0fdeb5768f31e64943f87f24a3cc43aed0fe21b6067af49b33d67ad249b349274f171d3c9587f0fe4ac5c882e9e1fba792b032063a77ace9dd3c0c74f255eb3da74f249d3c1368104e09c92826e9eb93a771f0fdc7c4b91712e25c3f896e3e45b8f896f59eb38f818e3dc7bd671f12e0640e71f2f9c7be3924f8df1cbe7c6e3e4938f71f2fdc7c6974ee9e34cbf89ce3dd3b8f7210fdc844c9171322643f898e4245b90898fd5fab907ace41c83f5721131eb3d77212a1c848592521642ca88a4e4249390720e9dc83aa826ea9d53a7754e4209b90754e3dc7b907c6e41c838f720ea9f1baaaecd01c137b87f0fdbdd766f75da1fc3fa48d99c2b7b7ace169d3667bcdee493de67ce9dd3b8182704dc0ba774eda209c13700e3dc7b3e7c6f8db338f71ee01f1be3680e41c837e899131bf390720d9e2644c⟩,
⟨70,6,[w 181,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c4e71ee15c83907aee41ef4a8720e41d53aa720e3dc8390754fb5c2c927bd249ef49574f255d3c4b71f12dc7c8b7212329bb85950f7a543de956e9e55ba7896e3e25b8f898e421fc3f⟩,
⟨70,6,[w 5,w 1,w 657,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba77bceb5d3b8571ee3dcf38f7c6e51c7b8f74f139c7b857ace15eb4927bd249ef3a7826e9e09b8f7c6e3df1b857ace15eb44c7bd149ef3a7826e9e09b8f7c6e3df1b90720ec9c2c3f7bd10def43f74f105d3c4b71f12dc7c8b87f1321fc8c⟩,
⟨70,5,[w 5,w 1,w 534,w 4,w 2,w 0],hints 0x1eb385712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba789ce3dc2b90720f5dc83de926e41c83aa754e41c7b90720ea9d938587ef7a21bde87ee9e20ba7896e3e25b8f87ce421fb90⟩,
⟨70,6,[w 291,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c4e71ee15c83907aee41ef4a8720e41d53aa720e3dc8390754ec9c2c3f7bd10def43f74f105d3c4b71f12dc7c3e87ee42abb85924f7a493de92ae9e4aba764ae3ebbb8f898e4245c3f⟩,
⟨70,5,[w 5,w 1,w 3,w 4,w 656,w 0],hints 0x1c4bde713249d1b8971ae3608ba774ef85c4b8f71ee95ef38f71f049c7ba789ce3dc4b88712f5dc83908a4f79d3bac74f051c7b9371ef91f6b89924f7a21bde8f2e9e3dba7896e3e25b8f8990fa2648c⟩,
⟨70,6,[w 5,w 673,w 1,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba77bceb5d3b8571ee3dcf38f7c6e51c7b8f74f139c7b857ace15eb44c7bd149ef3a7826e9e09b8f7c6e3df1b857ace15eb5797bcc9def3a7826e9e09b8f7c6e3df1b90720fb5c2c927bd249ef49574f255d3c4b71f12dc7c3e89922e1fc3f⟩,
⟨70,6,[w 196,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3cbf71ee15c83907aee41ef452720e41d53aa720e3dc8390754ec9c2c927bd249ef49574f255d3c8b71f23626390898e429c38597cf7a5f3de97ee9e5fba7896e3e26390898e421fc3f⟩,
⟨70,6,[w 5,w 1,w 3,w 778,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba77bceb5d3b85738e15ce3de822f7a08c9574f255d3b85738e15ce3de822f7a08c4b74f139d3b8f71ee15c83907aee41ef452720e41d53aa720ea9c8390754ea9c8390754fb5c2c3f7bd10def43f74f105d3c8b87f12e1fc8d898e4226390⟩,
⟨70,5,[w 5,w 655,w 3,w 4,w 2,w 0],hints 0x1eb385712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba792ee3dc2b90720f5dc83de8a4e41c83aa754e41c7b90720ea9f6b8587ef7a21bde87ee9e20ba787ae3e1fb8f898e4226390⟩,
⟨70,6,[w 374,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3cbf71ee15c83907aee41ef452720e41d53aa720e3dc8390754fb5c2c3f7bd10def43f74f105d3c3d87ee3e26390898e42ac385924f7a493de92ae9e4aba7896e3d95b90aeee4245c3f⟩,
⟨70,5,[w 5,w 1,w 3,w 654,w 2,w 0],hints 0x1ed38771ae35c3ba770f255d3c1375ae9dc3b8670ee79f0be07c3049c7b8f89ce9dc3b90720f6dc83e18a4e41d3b90721051c8b90720ea9d93878b8f8630be192ae9e20ba78970f625c8d898e4226390⟩,
⟨70,6,[w 5,w 1,w 742,w 3,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae1dc3ba77bceb5d3b85738e15ce3de822f7a08c4b74f139d3b85738e15ce3de822f7a08d7a74ecb5d3b8f71ee15c83907aee41ef452720e41d53aa720ea9c8390754ea9c8390754ec9c2c927bd249ef49574f255d3c3d89722e1fc3f898e4226390⟩,
⟨70,6,[w 163,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c6971ee15c83907aee41ef452720e41d53aa720e3dc8390754fb5c2c3f7bd10def43f74f10625b8f896e3e26390898e429cb85924f7a493de92ae9e34b8f8d2e3e353908d4e422e43f⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 653,w 2,w 0],hints 0x3d670ae25c4b9c70ae71c2c117bd045ef39c70ae71c2c117bd045ef3a774ee15c7b8f73ce3df1b9471ee3e25c4b71ee3e34c4e71ee15c83907aee41ef452720e41d53aa720e41d53aa720e3dc8390754ec9c2c5c7bd185ef43f87f2562e441896e3e25b8f898e4226390⟩,
⟨70,5,[w 5,w 1,w 3,w 4,w 608,w 0],hints 0x1eb385712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba789ce3dc2b90720f5dc83de926e41c83aa754e41c7b90720ea9d938587ef7a21bde87ee9e20ba7896e3e25b8f898e4226390⟩,
⟨70,6,[w 231,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c6971ee15c83907aee41ef452720e41d53aa720e3dc8390754ec9c2c5c7bd185ef45b8b8e9e25b8f896e3e26390898e42acb85662f7abe3de92ae9e25b8f896e3e26390898e421fc3f⟩,
⟨70,5,[w 5,w 1,w 4,w 652,w 2,w 0],hints 0x1eb385712e25c2b8f71f12dc7be3728e3dcf38570ee1e093de7c2f85d3b8f89ce3dc2b90720f5dc83de8a4e41c7b90720f91c83aa722e41f6b8587ef7a21bde896e3e25b8f87f17220c41898e4226390⟩,
⟨70,6,[w 5,w 1,w 3,w 755,w 4,w 2,w 0],hints 0x3d670ae25c4b9c70ae71c2c117bd045ef39c70ae71c2c117bd045ef3a774ee15c7b8f73ce3df1b9471ee3e34c4e71ee3ebd33371ee15c83907aee41ef452720e41d53aa720e41d53aa720e3dc8390754fb5c2c3f7bd10def45b92b0fe2e43f896e3e25b8f898e4226390⟩,
⟨70,6,[w 167,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c4e71ee15c83907aee41ef485720e41d53aa720e3dc8390754ec9c2c3f7bd10e1fba7882e9e25b8f896e3e26390898e429d385924f7a4aba792ae9e4238f908e3e42b9090ae423cc3f⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 2,w 472,w 0],hints 0x3d670af59c2bd670af59c2bde7bce71c2b8770ee9e09c1374ee9e09c1374ee15c7b8f73ce3df1be371ee3df1be371ee3dd3c4e71ee15c83907aee422644c720e4242c52720e41d53aa720e3dc8390754fb5c2c3f87f24a3cc438f2e9e3dba7896e3e25b8f898e4226390⟩,
⟨70,5,[w 5,w 1,w 3,w 728,w 2,w 0],hints 0x1eb385712e25ce38570ee1dd3bde75ae9dc2b8f71ee79c7be3728e3dc7ba792ee3dc2b90720f5dc83de8dae41c83aa754e41c7b90720ea9f6b8587ef7a21bde87ee9e20ba7896e3e25b8f898e4226390⟩,
⟨70,6,[w 308,w 5,w 1,w 3,w 4,w 2,w 0],hints 0xf59c2b89712e71c2b8770ee9def3ad74ee15c7b8f73ce3df1b9471ee3dd3c4e71ee15c83907aee41ef485720e41d53aa720e3dc8390754fb5c2c758f2f7a3cba78f6e9e25b8f896e3e26390898e42ad385924f799bba7af8e9e25b8f896e3e26390898e421fc3f⟩,
⟨70,5,[w 5,w 3,w 4,w 2,w 845,w 0],hints 0x1c2b90721131ebb85712e25ef3908a4e41ce38570ee1dd5390754e41d3c14758e9dc2b8f71ee79c838f720ea9c7be4726e3dc7ba789ce3dd9385898e422639087f1e621c4387ee9e20ba7896e3e25b8f⟩,
⟨70,6,[w 5,w 1,w 3,w 4,w 461,w 2,w 0],hints 0x3d670af59c2bd670af59c2bde7bce71c2b8770ee9e09c1374ee9e09c1374ee15c7b8f73ce3df1be371ee3df1be371ee3dd3c4e71ee15c83907aee4242c52720e42bcb39720e41d53aa720e3dc8390754ec9c2c759250fe3cc3f87ee9e20ba7896e3e25b8f898e4226390⟩,
⟨70,7,[w 5,w 1,w 3,w 4,w 2,w 0],hints 0x643249eb3d663ef79c2b8563af79eb389633249c2b8962b255ce39c626e9dc2b85622e9dce38761b255c2b87612e9e08ba760704def3deaf904e08badaf8e9def3a75fb12dc2b855f6e3dce38f5f2e3dc2b8f5eb12dce39eaf6e3def38faf6f8e08be35e2f8def3945d4e3e08b8f5cee3e5fb8f5cb1a5d3ba7af51a65fc4eaf4e3dd3b8f5c7131c2b855c2e41eb3905bee41c2b905b7131eb3d75aee42543905ab215ef3deaf321654452af2e41ef390af0e41d3b90af0eaa09baa5a6ea9d3baa598e4209b90592ea9c7b8f586e41f1b90aeee41c7b90aeeea9f1baa6f6dedbdbb26f70fdc2b856750fe4943f6711e5ef3de66d1e64944366b0fdef3de6690fe4ac3f665171d3ba76611724ac4165f0fdd3ba765d22e25c4b6590fdc7b8f6550fe25c4b65322dc7b8f65122e2644c64d0fdc83906490fe2644c64722dc8390⟩,
⟨70,8,[w 1,w 3,w 4,w 2,w 0,w 6],hints 0x6f6e159db856f73761fc3f6f7375bdbb26f6e161fb856f6f7a3cbde6f724a1fc3f6f724a3cc436f6f7a1fbde645249eb3d6640f79c2b8563cf79eb389635249c2b896f6e9e2e3a76f72561fc3f6f72562e4416f6e9e1fba762d255ce39c628e9dc2b85624e9dce38761d255c2b87614e9e08ba760904def3de70304e08bad702e9def3a76f6e3e1fb8f6f712e45c4b6f712e1fc4b6f6e3e45b8f5fd12dc2b855f8e3dce38f5f4e3dc2b8f5ed12dce39e700e3def38f700f8e08be35e4f8def3945d6e3e08b8f5d0e3e5fb8f5cd1a5d3ba76ff1a65fc4e6fee3dd3b8f6f6e421fb906f713245c4c6f71321fc4c6f6e4245b905c9131c2b855c4e41eb3905c0e41c2b905b9131eb3d75b0e42543905ad215ef3de6fd216544526fce41ef3906fae41d3b906faeaa09baa5a8ea9d3baa59ae4209b90594ea9c7b8f588e41f1b906f8e41c7b906f8ea9f1baa⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<416 then
  if i<192 then
   if i<96 then
    if i<32 then
     nb0[(i-0)]?
    else
     if i<64 then
      nb1[(i-32)]?
     else
      nb2[(i-64)]?
   else
    if i<128 then
     nb3[(i-96)]?
    else
     if i<160 then
      nb4[(i-128)]?
     else
      nb5[(i-160)]?
  else
   if i<288 then
    if i<224 then
     nb6[(i-192)]?
    else
     if i<256 then
      nb7[(i-224)]?
     else
      nb8[(i-256)]?
   else
    if i<352 then
     if i<320 then
      nb9[(i-288)]?
     else
      nb10[(i-320)]?
    else
     if i<384 then
      nb11[(i-352)]?
     else
      nb12[(i-384)]?
 else
  if i<608 then
   if i<512 then
    if i<448 then
     nb13[(i-416)]?
    else
     if i<480 then
      nb14[(i-448)]?
     else
      nb15[(i-480)]?
   else
    if i<544 then
     nb16[(i-512)]?
    else
     if i<576 then
      nb17[(i-544)]?
     else
      nb18[(i-576)]?
  else
   if i<704 then
    if i<640 then
     nb19[(i-608)]?
    else
     if i<672 then
      nb20[(i-640)]?
     else
      nb21[(i-672)]?
   else
    if i<768 then
     if i<736 then
      nb22[(i-704)]?
     else
      nb23[(i-736)]?
    else
     if i<800 then
      nb24[(i-768)]?
     else
      nb25[(i-800)]?
def fastViews : Fast.Table View := ⟨71,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨828,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 71 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn0 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn64 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn80 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn96 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn112 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 128 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn144 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 144 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn160 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 160 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn176 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 176 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn192 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 192 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn208 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 208 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn224 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 224 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn240 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 240 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn256 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 256 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn272 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 272 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn288 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 288 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn304 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 304 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn320 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 320 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn336 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 336 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn352 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 352 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn368 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 368 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn384 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 384 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn400 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 400 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn416 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 416 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn432 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 432 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn448 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 448 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn464 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 464 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn480 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 480 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn496 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 496 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn512 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 512 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn528 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 528 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn544 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 544 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn560 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 560 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn576 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 576 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn592 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 592 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn608 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 608 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn624 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 624 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn640 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 640 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn656 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 656 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn672 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 672 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn688 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 688 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn704 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 704 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn720 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 720 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn736 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 736 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn752 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 752 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn768 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 768 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn784 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 784 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn800 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 800 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn816 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 816 12 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 cn0 cn16
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mn1 cn32
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mn2 cn48
theorem mn4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mn3 cn64
theorem mn5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mn4 cn80
theorem mn6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mn5 cn96
theorem mn7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 16 mn6 cn112
theorem mn8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 144 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 128 16 mn7 cn128
theorem mn9 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 160 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 144 16 mn8 cn144
theorem mn10 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 176 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 160 16 mn9 cn160
theorem mn11 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 192 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 176 16 mn10 cn176
theorem mn12 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 208 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 192 16 mn11 cn192
theorem mn13 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 224 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 208 16 mn12 cn208
theorem mn14 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 240 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 224 16 mn13 cn224
theorem mn15 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 256 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 240 16 mn14 cn240
theorem mn16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 272 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 256 16 mn15 cn256
theorem mn17 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 288 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 272 16 mn16 cn272
theorem mn18 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 304 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 288 16 mn17 cn288
theorem mn19 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 320 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 304 16 mn18 cn304
theorem mn20 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 336 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 320 16 mn19 cn320
theorem mn21 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 352 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 336 16 mn20 cn336
theorem mn22 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 368 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 352 16 mn21 cn352
theorem mn23 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 384 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 368 16 mn22 cn368
theorem mn24 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 400 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 384 16 mn23 cn384
theorem mn25 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 416 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 400 16 mn24 cn400
theorem mn26 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 432 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 416 16 mn25 cn416
theorem mn27 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 448 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 432 16 mn26 cn432
theorem mn28 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 464 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 448 16 mn27 cn448
theorem mn29 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 480 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 464 16 mn28 cn464
theorem mn30 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 496 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 480 16 mn29 cn480
theorem mn31 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 512 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 496 16 mn30 cn496
theorem mn32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 528 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 512 16 mn31 cn512
theorem mn33 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 544 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 528 16 mn32 cn528
theorem mn34 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 560 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 544 16 mn33 cn544
theorem mn35 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 576 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 560 16 mn34 cn560
theorem mn36 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 592 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 576 16 mn35 cn576
theorem mn37 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 608 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 592 16 mn36 cn592
theorem mn38 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 624 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 608 16 mn37 cn608
theorem mn39 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 640 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 624 16 mn38 cn624
theorem mn40 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 656 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 640 16 mn39 cn640
theorem mn41 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 672 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 656 16 mn40 cn656
theorem mn42 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 688 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 672 16 mn41 cn672
theorem mn43 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 704 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 688 16 mn42 cn688
theorem mn44 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 720 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 704 16 mn43 cn704
theorem mn45 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 736 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 720 16 mn44 cn720
theorem mn46 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 752 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 736 16 mn45 cn736
theorem mn47 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 768 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 752 16 mn46 cn752
theorem mn48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 784 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 768 16 mn47 cn768
theorem mn49 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 800 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 784 16 mn48 cn784
theorem mn50 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 816 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 800 16 mn49 cn800
theorem mn51 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 828 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 816 12 mn50 cn816
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 828 = true := mn51
def rootViewIdx : Nat := 70

end SignedProjection

abbrev W64 := BitVec 64

def pt64 (m : ℕ) : X := fun i : Fin 7 =>
  match i.val with
  | 0 => m.testBit 0
  | 1 => m.testBit 1
  | 2 => m.testBit 2
  | 3 => m.testBit 3
  | 4 => false
  | 5 => m.testBit 4
  | _ => m.testBit 5

def proj64 (f : F) : W64 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 64 => f (pt64 m.val))).cast
    List.length_ofFn

theorem proj64_getLsbD (f : F) (m : ℕ) :
    (proj64 f).getLsbD m = if m < 64 then f (pt64 m) else false := by
  simp only [proj64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 64 <;> simp [hm]

def norm64 (w : W64) : W64 := if w[0] then ~~~w else w

theorem norm64_not (w : W64) : norm64 (~~~w) = norm64 w := by
  unfold norm64
  cases hw : w[0] <;> simp [hw]

set_option maxRecDepth 32000 in
theorem norm64_const (b : Bool) : norm64 (proj64 (fun _ => b)) = 0 := by
  cases b <;> decide +kernel

theorem norm64_zero : norm64 0 = 0 := by decide
theorem norm64_allOnes : norm64 (BitVec.allOnes 64) = 0 := by decide

theorem signedOps64_zero_bit (a b z : W64) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj64_not (f : F) : proj64 (fun x => !f x) = ~~~(proj64 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm]

theorem proj64_and (a b : F) : proj64 (comb true a b) = proj64 a &&& proj64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj64_getLsbD, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm, comb]

theorem proj64_or (a b : F) : proj64 (comb false a b) = proj64 a ||| proj64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj64_getLsbD, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm, comb]

def Holds64 (S : Finset W64) (w : W64) : Prop :=
  norm64 w = 0 ∨ norm64 w ∈ S

theorem holds64_comb (S : Finset W64) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds64 S (proj64 a)) (hb : Holds64 S (proj64 b)) :
    Holds64 S (proj64 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds64 (insert z S) (proj64 (comb t a b)) := by
  have h64 : ∀ (x y : W64) (hx : norm64 x = 0 ∨ norm64 x ∈ S) (hy : norm64 y = 0 ∨ norm64 y ∈ S),
      (norm64 (if t then x &&& y else x ||| y) = 0 ∨ norm64 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm64 (if t then x &&& y else x ||| y) = 0 ∨
        norm64 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W64, norm64 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm64 at hu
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
          rw [show (0 : W64) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W64) &&& y = 0 from BitVec.zero_and]; exact norm64_zero
      · left
        cases t
        · left
          change norm64 (BitVec.allOnes 64 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm64_allOnes
        · change norm64 (BitVec.allOnes 64 &&& y) = 0 ∨ norm64 (BitVec.allOnes 64 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W64) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W64) = 0 from BitVec.and_zero]; exact norm64_zero
      · left
        cases t
        · left
          change norm64 (x ||| BitVec.allOnes 64) = 0
          rw [BitVec.or_allOnes]; exact norm64_allOnes
        · change norm64 (x &&& BitVec.allOnes 64) = 0 ∨ norm64 (x &&& BitVec.allOnes 64) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm64 x ∨ x = ~~~(norm64 x) := by
      unfold norm64; cases h : x[0] <;> simp
    have ey : y = norm64 y ∨ y = ~~~(norm64 y) := by
      unfold norm64; cases h : y[0] <;> simp
    generalize hu_eq : norm64 x = u at hxm ex
    generalize hv_eq : norm64 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm64_not, norm64_zero, norm64_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm64, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W64) (hz : z ∈ SignedProjection.signedOps u v) : norm64 z = z := by
        unfold norm64; simp [signedOps64_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W64) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm64 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm64 (if t then x &&& y else x ||| y) = 0 ∨
            norm64 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj64 (comb t a b) = if t then proj64 a &&& proj64 b else proj64 a ||| proj64 b := by
    cases t
    · exact proj64_or a b
    · exact proj64_and a b
  rw [hc]
  exact h64 (proj64 a) (proj64 b) ha hb

theorem holds64_of_av {s : Set F} {S : Finset W64} (hS : ∀ g ∈ s, Holds64 S (proj64 g))
    {f : F} (hf : Av s f) : Holds64 S (proj64 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm64_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj64_not]; simpa [Holds64, norm64_not] using hS u hu

theorem prog_to_build64 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W64, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds64 S (proj64 g)) →
      norm64 (proj64 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds64_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds64_of_av hS ha
    have hhb := holds64_of_av hS hb
    rcases holds64_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps64_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars64 : List W64 :=
  [0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64,
   0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64]

def f1 : F := rs 4 false target

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1_norm : norm64 (proj64 f1) = 0xfca8f888fca80000#64 := by decide +kernel

def rootMatches64 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfca8f888fca80000#64 : W64) &&
      SignedProjection.vk v == 8 &&
      (SignedProjection.vs v).toFinset == vars64.toFinset

theorem no_f1_8 : ¬ CoreSigned.build SignedProjection.signedOps (0xfca8f888fca80000#64 : W64) 8 vars64.toFinset := by
  have shape : rootMatches64 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches64, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches64, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low9_f1 : Low 9 f1 := by
  intro k p
  by_contra hlt
  have hk : k ≤ 8 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f1)) k vars64.toFinset := by
    apply prog_to_build64 p vars64.toFinset
    · intro u hu
      simp only [vars64, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inl (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
    · rw [f1_norm]; decide
  rw [f1_norm] at hb
  exact no_f1_8 (SignedProjection.pad_build hk hb)

theorem nsmp1 : ¬ Smp 4 false target :=
  good_at (i := 4) (c := false) (f := target) 3 0 35 (by decide +kernel)

theorem low10_target : Low 10 target :=
  one 4 false nsmp1 low9_f1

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


theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 11 ≤ t := by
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
  have h10 := low10_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_97057__k11_aux

theorem PEqualNP.Outside.V_meta_97057__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555159894146141314422228385791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555159894146141314422228385791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97057__k11_aux.upper, PEqualNP.Outside.V_meta_97057__k11_aux.lower⟩
