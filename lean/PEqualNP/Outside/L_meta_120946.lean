import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120946_aux

open PEqualNP.CircuitLowerBounds

abbrev X := Fin 8 → Bool
abbrev F := X → Bool

def pt (n : ℕ) : X := fun i => n.testBit i.val

def target : F :=
  fun x : Fin 8 → Bool => decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

def witness_gates : List Gate :=
  [⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [13, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [16, 3]⟩, ⟨.or, [12, 18]⟩, ⟨.or, [20, 19]⟩]

theorem witness_mono : ∀ g ∈ witness_gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness_gates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

def encode8 (x : X) : ℕ :=
  (if x 0 then 1 else 0) + 2 * ((if x 1 then 1 else 0) + 2 * ((if x 2 then 1 else 0) +
  2 * ((if x 3 then 1 else 0) + 2 * ((if x 4 then 1 else 0) + 2 * ((if x 5 then 1 else 0) +
  2 * ((if x 6 then 1 else 0) + 2 * ((if x 7 then 1 else 0) + 2 * 0)))))))

theorem encode8_lt (x : X) : encode8 x < 256 := by
  unfold encode8
  have h0 : (if x 0 then 1 else 0) ≤ 1 := by split <;> omega
  have h1 : (if x 1 then 1 else 0) ≤ 1 := by split <;> omega
  have h2 : (if x 2 then 1 else 0) ≤ 1 := by split <;> omega
  have h3 : (if x 3 then 1 else 0) ≤ 1 := by split <;> omega
  have h4 : (if x 4 then 1 else 0) ≤ 1 := by split <;> omega
  have h5 : (if x 5 then 1 else 0) ≤ 1 := by split <;> omega
  have h6 : (if x 6 then 1 else 0) ≤ 1 := by split <;> omega
  have h7 : (if x 7 then 1 else 0) ≤ 1 := by split <;> omega
  omega

theorem tb0 (b : Bool) (n : ℕ) : ((if b then 1 else 0) + 2 * n).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

theorem tbs (b : Bool) (n k : ℕ) : ((if b then 1 else 0) + 2 * n).testBit (k + 1) = n.testBit k := by
  rw [Nat.testBit_succ]
  cases b <;> simp [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem pt_encode8 (x : X) : pt (encode8 x) = x := by
  funext i
  match i with
  | ⟨0, _⟩ => simp only [pt, encode8, tb0]; rfl
  | ⟨1, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl
  | ⟨2, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl
  | ⟨3, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl
  | ⟨4, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl
  | ⟨5, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl
  | ⟨6, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl
  | ⟨7, _⟩ => simp only [pt, encode8, tbs, tb0]; rfl

def checkEval : ℕ → Bool
  | 0 => true
  | n + 1 => (Circuit.eval ⟨witness_gates, 21⟩ (List.ofFn (pt n)) == target (pt n)) && checkEval n

theorem checkEval_sound {n m : ℕ} (h : checkEval n = true) (hm : m < n) :
    Circuit.eval ⟨witness_gates, 21⟩ (List.ofFn (pt m)) = target (pt m) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkEval, Bool.and_eq_true, beq_iff_eq] at h
    by_cases he : m = n
    · exact he ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem checkEval_ok : checkEval 256 = true := by decide +kernel

theorem witness_eval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨witness_gates, 21⟩ (List.ofFn x) = target x := by
  intro x
  have h := checkEval_sound checkEval_ok (encode8_lt x)
  rwa [pt_encode8 x] at h

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 8) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 8) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 8) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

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

theorem restrict {i : Fin 8} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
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

theorem strict {i : Fin 8} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

def stock : Set F := Set.range fun (i : Fin 8) (x : X) => x i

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


theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (Function.update (pt a) i false)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha ((hi (pt a) true).trans (hi (pt a) false).symm)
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

abbrev Word := BitVec 128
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
abbrev V64 := BitVec 128

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 128) (qq : q < 128)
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
abbrev View := Word × Fin 128 × Word × List Word × Nat × Nat
abbrev Node := Nat × Nat × List Word × Nat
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

def nodupB : List Word → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

theorem nodupB_sound {ws : List Word} (h : nodupB ws = true) : ws.Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨h1, h2⟩
    exact List.nodup_cons.mpr ⟨fun hm => by rw [List.contains_iff_mem.mpr hm] at h1; exact Bool.noConfusion h1, ih h2⟩

def cutCheckGo (m : Word) (a : Fin 128) (out : List Word) (zacc : List Word) : List Word → Option Nat
  | [] => some zacc.length
  | x :: xs =>
    let w := signedPin m a x
    if w == 0 then
      cutCheckGo m a out (if zacc.contains x then zacc else x :: zacc) xs
    else if out.contains w then
      cutCheckGo m a out zacc xs
    else none

theorem cutCheckGo_sound (m : Word) (a : Fin 128) (out zacc xs : List Word) {n : Nat}
    (hnd : zacc.Nodup)
    (hok : cutCheckGo m a out zacc xs = some n) :
    avail (signedPin m a) xs.toFinset ⊆ out.toFinset ∧
    n = (zacc.toFinset ∪ xs.toFinset.filter (fun x => signedPin m a x = 0)).card := by
  induction xs generalizing zacc with
  | nil =>
    simp only [cutCheckGo, Option.some.injEq] at hok
    have hav : avail (signedPin m a) ([] : List Word).toFinset = ∅ := by simp [avail]
    have hfl : (([] : List Word).toFinset.filter fun x => signedPin m a x = 0) = ∅ := by simp
    rw [hav, hfl, Finset.union_empty, ← hok, List.toFinset_card_of_nodup hnd]
    exact ⟨Finset.empty_subset _, rfl⟩
  | cons x xs ih =>
    simp only [cutCheckGo] at hok
    set w := signedPin m a x
    by_cases hw0 : w == 0
    · rw [if_pos hw0] at hok
      have hw0' : signedPin m a x = 0 := beq_iff_eq.mp hw0
      have hav : avail (signedPin m a) (x :: xs).toFinset = avail (signedPin m a) xs.toFinset := by
        ext y; simp only [avail, Finset.mem_erase, Finset.mem_image, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨hy0, z, rfl | hz, rfl⟩
          · exact (hy0 hw0').elim
          · exact ⟨hy0, z, hz, rfl⟩
        · rintro ⟨hy0, z, hz, rfl⟩
          exact ⟨hy0, z, Or.inr hz, rfl⟩
      have hfl : (x :: xs).toFinset.filter (fun z => signedPin m a z = 0) =
          insert x (xs.toFinset.filter (fun z => signedPin m a z = 0)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨rfl | hy, hz⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hz⟩
        · rintro (rfl | ⟨hy, hz⟩)
          · exact ⟨Or.inl rfl, hw0'⟩
          · exact ⟨Or.inr hy, hz⟩
      by_cases hzc : zacc.contains x = true
      · rw [if_pos hzc] at hok
        obtain ⟨hsub, hcard⟩ := ih zacc hnd hok
        rw [hav, hfl]
        refine ⟨hsub, ?_⟩
        rw [hcard]; congr 1; ext y
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
        have hxm : x ∈ zacc := List.contains_iff_mem.mp hzc
        constructor
        · rintro (hy | hy)
          · exact Or.inl hy
          · exact Or.inr (Or.inr hy)
        · rintro (hy | rfl | hy)
          · exact Or.inl hy
          · exact Or.inl hxm
          · exact Or.inr hy
      · rw [if_neg hzc] at hok
        have hxm : x ∉ zacc := fun h => hzc (List.contains_iff_mem.mpr h)
        obtain ⟨hsub, hcard⟩ := ih (x :: zacc) (List.nodup_cons.mpr ⟨hxm, hnd⟩) hok
        rw [hav, hfl]
        refine ⟨hsub, ?_⟩
        rw [hcard]; congr 1; ext y
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ((rfl | hy) | hy)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hy
          · exact Or.inr (Or.inr hy)
        · rintro (hy | rfl | hy)
          · exact Or.inl (Or.inr hy)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hy
    · rw [if_neg hw0] at hok
      have hw0' : signedPin m a x ≠ 0 := fun h => hw0 (beq_iff_eq.mpr h)
      by_cases hout : out.contains w = true
      · rw [if_pos hout] at hok
        have hwm : signedPin m a x ∈ out := List.contains_iff_mem.mp hout
        obtain ⟨hsub, hcard⟩ := ih zacc hnd hok
        have hav_eq : avail (signedPin m a) (x :: xs).toFinset = insert (signedPin m a x) (avail (signedPin m a) xs.toFinset) := by
          ext y; simp only [avail, Finset.mem_erase, Finset.mem_image, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
          constructor
          · rintro ⟨hy0, z, rfl | hz, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy0, z, hz, rfl⟩
          · rintro (rfl | ⟨hy0, z, hz, rfl⟩)
            · exact ⟨hw0', x, Or.inl rfl, rfl⟩
            · exact ⟨hy0, z, Or.inr hz, rfl⟩
        have hfl : (x :: xs).toFinset.filter (fun z => signedPin m a z = 0) =
            xs.toFinset.filter (fun z => signedPin m a z = 0) := by
          ext y; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
          constructor
          · rintro ⟨rfl | hy, hz⟩
            · exact (hw0' hz).elim
            · exact ⟨hy, hz⟩
          · rintro ⟨hy, hz⟩
            exact ⟨Or.inr hy, hz⟩
        rw [hav_eq, hfl]
        exact ⟨Finset.insert_subset (List.mem_toFinset.mpr hwm) hsub, hcard⟩
      · rw [if_neg hout] at hok; contradiction

def cutOK (v : View) (g : Word) (k : Nat) (ws : List Word) (recipe : Nat) : Bool :=
  let pg := signedPin (vm v) (va v) g
  if pg != vg v || pg == 0 then false else
    match recipeRun 12 recipe (vs v) with
    | none => false
    | some (rs,out) =>
      match cutCheckGo (vm v) (va v) out [] ws with
      | none => false
      | some nz => decide (rs.length + k ≤ vk v + nz)

theorem cutOK_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {recipe : Nat}
    (hv : ViewOK v) (hc : cutOK v g k ws recipe = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [cutOK] at hc
  split at hc <;> try contradiction
  rename_i ok
  split at hc <;> try contradiction
  rename_i rs out hr
  split at hc <;> try contradiction
  rename_i nz hcc
  have good : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using ok
  obtain ⟨hsub, hcard⟩ := cutCheckGo_sound (vm v) (va v) out [] ws List.nodup_nil hcc
  rw [List.toFinset_nil, Finset.empty_union] at hcard
  have hle : rs.length + k ≤ vk v + lost (signedPin (vm v) (va v)) ws.toFinset := by
    have h1 := of_decide_eq_true hc
    rw [hcard] at h1
    exact h1
  exact exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs good.2
    (good.1 ▸ hv) (recipeRun_sound _ _ _ hr) hsub hle

end SignedProjection


namespace SignedProjection.Fast
abbrev Table (α : Type) := Nat × (Nat → Option α)
def get {α : Type} (t : Table α) (i : Nat) : Option α := if i < t.1 then t.2 i else none

def checkHint (views : Table View) (nodes : Table Node) (vID : Nat) (g : Word)
    (k : Nat) (ws : List Word) (hint : Nat) : Bool :=
  let val := hint/4
  match hint % 4 with
  | 0 => mismatch g ws (val % 128) ((val/128)%128)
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

def scanStream (labelAt : Nat → Nat) {α : Type} (f : Nat → α → Bool) : Nat → Nat → List α → Bool
  | _, _, [] => true
  | prev, enc, x::xs =>
    if enc % 2 == 0 then
      f prev x && scanStream labelAt f prev (enc / 2) xs
    else if (enc / 2) % 2 == 0 then
      let v := labelAt ((enc / 4) % 8)
      f v x && scanStream labelAt f v (enc / 32) xs
    else if (enc / 4) % 2 == 0 then
      let v := labelAt (8 + ((enc / 8) % 32))
      f v x && scanStream labelAt f v (enc / 256) xs
    else if (enc / 8) % 2 == 0 then
      let v := labelAt (40 + ((enc / 16) % 128))
      f v x && scanStream labelAt f v (enc / 2048) xs
    else
      let v := labelAt (168 + ((enc / 16) % 32768))
      f v x && scanStream labelAt f v (enc / 524288) xs

theorem scanStream_sound (labelAt : Nat → Nat) {α : Type} (f : Nat → α → Bool) {prev enc : Nat} {xs : List α}
    (ok : scanStream labelAt f prev enc xs = true) {x : α} (hx : x ∈ xs) : ∃ j, f j x = true := by
  induction xs generalizing prev enc with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [scanStream] at ok
    split at ok
    · have parts := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp hx with rfl | hm
      · exact ⟨_, parts.1⟩
      · exact ih parts.2 hm
    · split at ok
      · have parts := Bool.and_eq_true_iff.mp ok
        rcases List.mem_cons.mp hx with rfl | hm
        · exact ⟨_, parts.1⟩
        · exact ih parts.2 hm
      · split at ok
        · have parts := Bool.and_eq_true_iff.mp ok
          rcases List.mem_cons.mp hx with rfl | hm
          · exact ⟨_, parts.1⟩
          · exact ih parts.2 hm
        · split at ok
          · have parts := Bool.and_eq_true_iff.mp ok
            rcases List.mem_cons.mp hx with rfl | hm
            · exact ⟨_, parts.1⟩
            · exact ih parts.2 hm
          · have parts := Bool.and_eq_true_iff.mp ok
            rcases List.mem_cons.mp hx with rfl | hm
            · exact ⟨_, parts.1⟩
            · exact ih parts.2 hm

def evalNode (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node) (a : Node) : Bool :=
  match (get views (nv a)) with
  | none => false
  | some v => nodupB (ns a) && (ns a != [vg v]) &&
    match nk a with
    | 0 => true
    | k+1 => scanStream labelAt (fun h ws => checkHint views nodes (nv a) (vg v) k ws h) 0 (nh a)
               (children k (ns a))

def evalRoot (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node) (i : Nat) (v : View) : Bool :=
  scanStream labelAt (fun h ws => checkHint views nodes i (vg v) (vk v) ws h) 0 (vh v) (vs v).sublists

theorem view_from_earlier (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node) (vID : Nat) (v : View)
    (hv : (get views vID) = some v)
    (earlier : ∀ i < vID, ∀ w, (get views i) = some w → ViewOK w)
    (hroots : evalRoot labelAt views nodes vID v = true)
    (hnodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode labelAt views nodes a = true) :
    ViewOK v := by
  have closed (k : Nat) : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps (vg v) k (ns a).toFinset := by
    induction k with
    | zero =>
      intro i a found owner fuel h
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,bne_iff_ne] at ok
      exact ok.2 (singleton_list (nodupB_sound ok.1) h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,bne_iff_ne] at ok
      apply step_no _ _ _ (nodupB_sound ok.1.1) ok.1.2
      intro ws hm
      obtain ⟨j,good⟩ := scanStream_sound labelAt _ ok.2 hm
      exact checkHint_sound earlier ih good
  intro build_
  classical
  obtain ⟨S, sub, path⟩ := CoreSigned.compress build_
  let ws := (vs v).filter (· ∈ S)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  obtain ⟨q,hq⟩ := scanStream_sound labelAt _ hroots (show ws ∈ (vs v).sublists from
    List.mem_sublists.mpr (List.filter_sublist ..))
  exact checkHint_sound earlier (closed _) hq (eq.symm ▸ path)

theorem whole_sound (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node)
    (allRoots : ∀ (i : Nat) (v : View), (get views i) = some v → evalRoot labelAt views nodes i v = true)
    (allNodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode labelAt views nodes a = true)
    (i : Nat) (v : View) (hv : (get views i) = some v) : ViewOK v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih => exact view_from_earlier labelAt views nodes i v hv ih (allRoots i v hv) allNodes

def checkRootAt (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get views i) with
  | some v => evalRoot labelAt views nodes i v
  | none => true

def checkNodeAt (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get nodes i) with
  | some a => evalNode labelAt views nodes a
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

def PassRange (c : Nat → Bool) (s e : Nat) : Prop := ∀ i, s ≤ i → i < e → c i = true

theorem rb {c : Nat → Bool} {s n : Nat} (ok : passBlock c s n = true) :
    PassRange c s (s + n) := fun _ lo hi => block_at c ok lo hi

theorem rm {c : Nat → Bool} {s m e : Nat}
    (h1 : PassRange c s m) (h2 : PassRange c m e) : PassRange c s e := by
  intro i lo hi
  by_cases hm : i < m
  · exact h1 i lo hm
  · exact h2 i (by omega) hi

theorem certified_view (labelAt : Nat → Nat) (views : Table View) (nodes : Table Node)
    (roots : PassRange (checkRootAt labelAt views nodes) 0 views.1)
    (states : PassRange (checkNodeAt labelAt views nodes) 0 nodes.1)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound labelAt views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := Nat.lt_of_not_ge fun lo => by simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := roots j (Nat.zero_le _) hj
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := Nat.lt_of_not_ge fun lo => by simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := states j (Nat.zero_le _) hj
    simpa [checkNodeAt,ha] using ok

end SignedProjection.Fast


namespace SignedProjection
def wb0 : Array (BitVec 128) := #[0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000,0xcccccccccccccccccccccccccccccccc,0xff00ff0000000000ff00ff00000000,0xf000f000f000f000f000f000f000f0,0xcccc0000cccc0000cccc0000cccc,0xffff000000000000ffff00000000]
def wb1 : Array (BitVec 128) := #[0xffffffffffffffff0000000000000000,0xffffffff00000000ffffffff00000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xaaaa0000aaaa0000aaaa0000aaaa,0xff000000ff000000ff000000ff00,0xff000000ff000000ff000000ff0000,0xff00ff00ff00ff0000000000000000,0xf0f00000f0f00000f0f00000f0f0]
def wb2 : Array (BitVec 128) := #[0xcc00cc00cc00cc00cc00cc00cc00cc,0xffff0000ffff0000000000000000,0xaa00aa00aa00aa00aa00aa00aa00aa,0xaaaaaaaa00000000,0xf0f00000f0f00000,0x30003000c000c00030003000c000c0,0x3333000000000000cccc00000000,0x5a005a00000000005a005a00000000]
def wb3 : Array (BitVec 128) := #[0xc0c0000c0c000000c0c0000c0c0,0xf0000f00f0000f00,0xa0a0a0a050505050,0xc0c00c0cc0c00c0c,0xf0f00f0f00000000,0xa0a00a0aa0a00a0a,0x8888888844444444,0xaa00aa0055005500]
def wb4 : Array (BitVec 128) := #[0xaaaa000055550000,0xf000000f00000000f000000f000,0x5a005a005a005a0000000000000000,0x33003300cc00cc0000000000000000,0x2222000022220000888800008888,0x33000000cc00000033000000cc0000,0x3300000033000000cc000000cc00,0x5a0000005a0000005a0000005a0000]
def wb5 : Array (BitVec 128) := #[0xa0a0000a0a000000a0a0000a0a0,0x500050005000500050005000500050,0xa0a0a0a050505050000000000000000,0x330033000000000033003300000000,0x33333333000000000000000000000000,0xa0a0a0a000000000a0a0a0a00000000,0xf0f0000000000000f0f00000000,0x22222222000000000000000022222222]
def wb6 : Array (BitVec 128) := #[0x3030000030300000c0c00000c0c0,0x220022008800880022002200880088,0xf0f0000f0f00000000000000000,0x480048004800480048004800480048,0x30303030000000000000000030303030,0x8080808040404040808080804040404,0x33003300000000000000000033003300,0xa0a0000050500000a0a000005050000]
def wb7 : Array (BitVec 128) := #[0x3333000033330000000000000000,0xffff0000ffff0000f0f00000f0f0,0xee00ee00ee00ee00ee00ee00ee00ee,0xffffffffffffffffaaaaaaaaaaaaaaaa,0x33330000000000000000000033330000,0x22222222222222222222222222222222,0xa000a00050005000a000a0005000500,0x100010001000100010001000100010]
def wb8 : Array (BitVec 128) := #[0x110011000000000011001100000000,0xf0f00000000,0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,0x3333000033330000c0c00000c0c0,0xf0f0f0f0f0f0f0f0000000000000000,0xff00ff00ff00ff00ff000000ff0000,0xf0f00000f0f00000f0f00000f0f0000,0x33003300330033003300330033003300]
def wb9 : Array (BitVec 128) := #[0xffaa0000ffaa0000ffaa0000ffaa,0x30303030303030303030303030303030,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,0x33333333333333330000000000000000,0x33330000333300003333000033330000,0xf000f000f000f000f000f000f000f00,0x33333333000000003333333300000000,0xf0f0f0f000000000f0f0f0f00000000]
def wb10 : Array (BitVec 128) := #[0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee,0x33333333000000000000000022222222,0xa0a0a0a050505050a0a0a0a00000000,0xffff0000ffff0000aaaa0000aaaa,0xff00ff00ff00ff00cc00cc00cc00cc,0xffff0000ffff0000ff000000ff00,0xff00ff00ff00ff00aa00aa00aa00aa,0xfafa0000fafa0000fafa0000fafa]
def wb11 : Array (BitVec 128) := #[0xff00aa00ff00aa00ff00aa00ff00aa,0xfff00000fff00000fff00000fff0,0xff00cc00ff00cc00ff00cc00ff00cc,0xfafafafafafafafafafafafafafafafa,0xfffffffffffffffff0f0f0f0f0f0f0f0,0xf0a0000f0a000000f0a0000f0a0,0x33003300cc00cc0033000000cc0000,0x5a005a005a005a005a0000005a0000]
def wb12 : Array (BitVec 128) := #[0x3322000033220000cc880000cc88,0xaaaaaaaaaaaaaaaa,0x3000000000000000300000000,0x33333333333333332222222222222222,0x300030003000300030003000300030,0x33333300000000000000000033333300,0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a,0x555555550000000000000000]
def wb13 : Array (BitVec 128) := #[0x33333030000000000000000033333030,0x505050500000000050505050,0x550055000000000055005500,0xf0f00000f0f0000000000000000,0xffffffff00000000,0xf0f00000f0f0,0xc0c00000c0c00000c0c00000c0c,0x550055000000000055005500000000]
def wb14 : Array (BitVec 128) := #[0xa0a0a00050505000a0a0a0005050500,0xa080a08050405040a080a0805040504,0xcccc0000cccc,0xffff00000000,0x220022002200220022002200220022,0x440044004400440044004400440044,0xffff0000,0xaaaaaaaa]
def wb15 : Array (BitVec 128) := #[0xcccccccc,0x555500000000000055550000,0xcccccccccccccccc,0xffff0000ffff0000,0x3232000032320000c8c80000c8c8,0xf0f0000f0f000000f000000f000,0x5a0048005a0048005a0048005a0048,0x444444440000000044444444]
def wb16 : Array (BitVec 128) := #[0xf0f0f0f0,0x5a005a005a005a0048004800480048,0xffffffffffffffffcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x330000003300000033000000330000,0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc,0x330033003300330000000000000000,0xaaaa0000aaaa]
def wb17 : Array (BitVec 128) := #[0x3330000033300000ccc00000ccc0,0xff000000ff000000f0000000f0,0x33003300cc00cc0022002200880088,0xff00ff00,0xee000000ee000000ee000000ee,0xa0a00000a0a00000a0a00000a0a,0xff000000ff00,0x33002200cc00880033002200cc0088]
def wb18 : Array (BitVec 128) := #[0xf0000000f0000000f0000000f00,0xf0f0000f0f000000a0a0000a0a0,0x550055005500550000000000000000,0x550000005500000055000000550000,0x5050000050500000505000005050,0xaa00aa00aa00aa,0x5555000000000000555500000000,0x4444000044440000444400004444]
def wb19 : Array (BitVec 128) := #[0xff000000ff0000000000000000,0xf000f000f000f0,0xf0000000f0000000f0000000f0,0xee00ee00ee00ee,0xff000000ff0000,0xcc000000cc000000cc000000cc,0xcc00cc00cc00cc,0x5500000055000000550000005500]
def wb20 : Array (BitVec 128) := #[0xff00ff00000000,0x5555000055550000505000005050,0xaa000000aa000000aa000000aa,0xff00000000000000ff00000000,0x5555000055550000000000000000,0xffffffffffffffffffffffff00000000,0xff000000ff000000aa000000aa,0xa0a0a0a050505050808080804040404]
def wb21 : Array (BitVec 128) := #[0xffffffffaaaaaaaaffffffffaaaaaaaa,0xa0a0a0a050500000a0a0a0a05050000,0x222200000000,0x303030300000000030303030,0x50000000500000,0x33223322000000000000000033223322,0xa000a00000000,0x10001000000000001000100000000]
def wb22 : Array (BitVec 128) := #[0x33333333000000000000000033003300,0x32323232000000000000000032323232,0xffffffffccccccccffffffffcccccccc,0x33333333000000000000000030303030,0x30300000000,0xfffffffff0f0f0f0fffffffff0f0f0f0,0xa0a0a0a050505050a0a000005050000,0xc0c0c0c000000000c0c0c0c]
def wb23 : Array (BitVec 128) := #[0x303000000000000000000000000,0xa0a0a0a040404040a0a0a0a04040404,0xff00ff00ff00ff00,0x303000000000000030300000000,0x33333333333333333030303030303030,0x30003000000000003000300000000,0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e,0xcccc000000000000cccc]
def wb24 : Array (BitVec 128) := #[0x3030000000000000000,0x33000000000000000000000000,0x5a005a005a005a005a005a00000000,0x50000000500000000000000000,0xf000000f00000,0x3333000033000000cccc0000cc00,0xf00000000,0x3333000022220000cccc00008888]
def wb25 : Array (BitVec 128) := #[0x33003000cc00c00033003000cc00c0,0x48004800480048,0xc0c0,0xa000000a00000000a000000a0,0x550000005500000000000000000,0x33000000000000,0xffff0000000000000000,0x101000000000000010100000000]
def wb26 : Array (BitVec 128) := #[0x33000000cc0000000000000000,0xff00000000000000ff00,0x30003000c000c0,0x30000000c000000030000000c0,0x3333000000000000000000000000,0xf00000f000000,0x440000004400000044000000440,0x330033000000]
def wb27 : Array (BitVec 128) := #[0x44008800440088,0x202000000000000020200000000,0x50000000500000005000000050,0x1000100000000000100010,0xc000c0c000c00,0x22002200880088,0x33000000000000003300000000,0x5500aa00000000]
def wb28 : Array (BitVec 128) := #[0x1111111100000000000000000000,0x1111000000000000444400000000,0xf000f00000000000f000f00000000,0x11000000000000001100000000,0x48000000480000004800000048,0xf000000000000000f00000000,0xc000c00c000c0,0x22000000880000002200000088]
def wb29 : Array (BitVec 128) := #[0x55000000000000550000000000,0x3000300000000,0x505000000000000050500000000,0x5a000000000000005a00000000,0x550000000000000055000000000,0x2222000022220000222200002222,0x30300000,0x50000000500000500000005000]
def wb30 : Array (BitVec 128) := #[0xcc00,0x3300000000000000cc00000000,0xe0e0000e0e000000e0e0000e0e0,0xc000000c00000000c000000c0,0x3300000033000000330000003300,0xf000f000f000f0000000000000000,0xa000000000000000a00000000,0x303030300000]
def wb31 : Array (BitVec 128) := #[0x5a0000005a0000000000000000,0xf0c0000f0c000000f0c0000f0c0,0x500000000000000050000000000,0x505000050500000000000000000,0xfcfcfcfc00000000fcfcfcfc,0x11000000110000000000000000,0x1111000011110000404000004040,0x3030]
def wb32 : Array (BitVec 128) := #[0x33003300000000,0x1111000044440000000000000000,0x33000000cc0000,0x500000050000000050000005000,0xf0000000f0000000f0000000f0000,0xf000f00000000000f000f0,0xc000c000c000c000c000c000c000c,0x1100000011000000440000004400,0x1010101000000000101010100000,0x404000040400000040400004040,0x1111000000000000000000000000,0x22008800220088,0x3333000000000000333300000000,0x1100110000000000110011000000,0x5a005a005a0000005a005a005a0000,0x3300000033000000c0000000c0]
def wb33 : Array (BitVec 128) := #[0xf000f00000000,0x33003300cc00cc0030003000c000c0,0x40004040004000004000404000400,0x5a005a00000000,0x5000000050000000a0000000a0,0xa000a0a000a00,0xaaaa000000000000aaaa,0x30003000000000000000000000000,0x44000000440000008800000088,0x55000000550000000000000000,0x50000050000000005000005000000,0x50005050005000000000000000000,0x1010000010100000404000004040,0x50005000500050,0x20002000000000002000200000000,0xa000a00000000000a000a00000000]
def wb34 : Array (BitVec 128) := #[0xaa00aa0000000000aa00aa,0x1100000044000000110000004400,0x5a0000005a0000,0xff00ff0000000000000000,0xff00000000000000ff0000,0xf000000f00000000000000000,0x5000a0005000a0,0x1010000040400000101000004040,0x3300cc00000000,0x3000000030000000c0000000c0,0x22000000220000008800000088,0x44000000440000440000004400,0x5500000000000000aa00000000,0xa000a00a000a0,0x1111000000000000111100000000,0x222222220000]
def wb35 : Array (BitVec 128) := #[0x3030000030300000303000003030,0x3000c0003000c0,0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c,0xf0f00f00f0f00f00,0xffffffffffffffffeeeeeeeeeeeeeeee,0xaaaaaaaa50505050,0x580058005800580058005800580058,0xff00ff00aa00aa00ff00ff00aa00aa,0xaa88aa8855445544,0x3333000033330000222200002222,0xa0a0000a0a000000f0f0000a0a0,0xf0f00a0af0f00a0a,0x33001100cc00000033001100cc0000,0xaaaaaaaa55550000,0xf0f00c0cf0f00c0c,0xaaaaa0a055555050]
def wb36 : Array (BitVec 128) := #[0x5a005a005a005a0010001000100010,0xaaaaaaaa44444444,0xa0a0a0a04040404,0xff00ff00ff00ff00fa00fa00fa00fa,0xfffffffffffffffffafafafafafafafa,0xaaaaaa0055555500,0xf0c00f0cf0c00f0c,0xff00cc00ff00cc,0x5a0010005a0010005a0010005a0010,0xf0f00f0ff0000f00,0xaaaaaaaa55005500,0xf000f000f000f000a000a000a000a,0xf0f0000000000000f0f0,0xffffffffffffffff0a0a0a0a0a0a0a0a,0xeeeeeeeeeeeeeeee,0xff00ff00ff00ff00ff00cc00ff00cc]
def wb37 : Array (BitVec 128) := #[0xa000a000a000a000a000a000a000a,0xa8a8a8a854545454,0x330033003300330033000000330000,0xf000000f00000000f0f0000f000,0xfa000000fa000000fa000000fa,0xff000000ff000000cc000000cc,0x303000003030000000000000000,0xeeee0000eeee0000eeee0000eeee,0xcc00cc0000000000cc00cc,0x33003300cc00cc0011001100000000,0xffff0000ffff0000ffaa0000ffaa,0xe0e00e0ee0e00e0e,0xffff0000ffff0000eeee0000eeee,0xfc00fc00fc00fc00fc00fc00fc00fc,0x5550000055500000555000005550,0xf0f00f0ff0f00000]
def wb38 : Array (BitVec 128) := #[0xffcc0000ffcc0000ffcc0000ffcc,0xf0a00000f0a00000f0a00000f0a,0xff00ff00ff00ff00ff00ff00000000,0xa0a0a0a05050000,0xffaa0000ffaa,0xff00f000ff00f000ff00f000ff00f0,0xff00ff00ff00ff00f000f000f000f0,0x550055005500550055000000550000,0xffff0000ffff0000ffff00000000,0x32323232323232323232323232323232,0x330033008800880033003300880088,0xffff0000ff000000ffff0000ff00,0xffff0000aaaa0000ffff0000aaaa,0x5555000055550000550000005500,0xf0f00f0fa0a00a0a,0xf0f0000f0f000000f0f00000000]
def wb39 : Array (BitVec 128) := #[0xff00ff00ff000000ff00ff00ff0000,0xfcfc0000fcfc0000fcfc0000fcfc,0xff00ff00ff00ff00ff00aa00ff00aa,0xfffa0000fffa0000fffa0000fffa,0xff00aa00ff00aa,0x80208020000000008020802,0x505000050500000050000005000,0x50005000000000005000500000000,0x20002000000000000000000020002,0x20002008000800002000200800080,0xa0000000500000,0x10008000100080,0x90900000,0x3000000c000000003000000c00000,0x11111111000000000000000011001100,0x4000400000000000400040]
def wb40 : Array (BitVec 128) := #[0xa0a0a0a000000000a0a0a0a,0x820000004100,0xc030000000000000000,0x202002020000000020200202,0x220000004400,0x820000000000000082,0x40040000400400,0x90000000900000,0x5a005a005a005a005a0048005a0048,0x2000020000000000200002,0xc000000000000000c00,0x3030303030303030202020202020202,0x8200820000000000820082,0x5000000000000000500000,0x80008000400040,0x330033000000000033003300]
def wb41 : Array (BitVec 128) := #[0x202000001010000000000000000,0x40000000400000000400000004,0x82000000410000,0x330022003300220033002200330022,0x30000300,0xff00f000ff00f0,0x3000000000000000300,0x300000000000000030000,0x11008800000000,0x300000000000000000000000c00,0x120012001200120012000000120000,0x2000000800000000200000080,0x480058004800580048005800480058,0x50050000000000,0x800000804000004,0x2020020200000000]
def wb42 : Array (BitVec 128) := #[0x1400000000000000140000,0x5544000055440000554400005544,0xa0000a00000000,0x300000c000000,0x3300,0x5000500000000000000000,0x3333000000000000000000002222,0x2000200800080,0x222222220000000022222222,0x333333330000000000000000,0x4000040000400004,0x5000000000500000,0x5000050000000000,0xc0000c00,0x50500000000,0x22000000000088]
def wb43 : Array (BitVec 128) := #[0x80800808,0xa000005000000,0xa000000050000,0x500050000000000000000,0x500000000000000050000,0xc000c0,0x2200000011000000,0x3000030000000000000000,0xf0f0000f0f00000050500000000,0x300000000000c0,0x10001004000400000000000000000,0x2000020010000100,0x303303000000000000000000000,0x30000000000000000000000030000,0xa00000a00000000,0x2000020000200002]
def wb44 : Array (BitVec 128) := #[0x101001010000000000000000,0x3000000000300000,0x303000000000000000000000c0c0,0x300000c000000000300000c000000,0x3030000000000000000000003030,0x4010000040100000,0x4010040100000000,0x1200120000000000000000,0x330033003300330022002200220022,0x11111111000000000000000010101010,0x10001000100010,0x40400000000000004040,0xc30000,0x802000004010000,0xc3c30000000000000000,0x33000000330000000000000000]
def wb45 : Array (BitVec 128) := #[0xa000a005000500000000000000000,0x800080004000400,0x400040000000000040004,0x2020000000000000808,0xc0300000,0xa000000500000000000000000,0xf0f0f0f0000000000000000,0x3332000033320000ccc80000ccc8,0xf0f0000000000000f0f0000,0x3000000000000000300000,0xf000f00000000000f000f00,0x828200000000,0x30000c00,0x3000000c00000,0xf0f0000f0f000000f0a0000f0a0,0x500000005000000050000000500]
def wb46 : Array (BitVec 128) := #[0x441100000000,0x100100000000000010010000000,0x11000000110000,0x90000900,0xff000000ff000000fa000000fa,0x3300000000000000000000003300,0xc300c30000000000000000,0xf0a0000f0a0,0x500000000500000000000000000,0x30000000000030,0x4000040040000400,0x50505050000000005050000,0x8020802,0x8000800400040,0x20002000100010000000000000000,0x2000002010000010]
def wb47 : Array (BitVec 128) := #[0xa000000050000000000000000,0x101101000000000000000000000,0xa000000500000000a000000500000,0xcccccccceeeeeeeecccccccceeeeeeee,0x3333000033330000cc000000cc00,0x3020000030200000c0800000c08,0x1110000011100000444000004440,0x202000000000000000000000202,0x2222,0x300300000000000030030000000,0x300000000000000030000000000,0x8000800040004,0x202202000000000020220200000,0x200000001000000020000000100,0x33002200cc0088,0x802000004010]
def wb48 : Array (BitVec 128) := #[0x1100000000000000000011000000,0x50000000000000000a00000000,0x10000000400000001000000040000,0xc000c00000000000c000c00,0x110011004400440011000000440000,0x10000040000000001000004000000,0x40000800400008,0x10000004000000001000000400000,0x50000500000000,0x220022008800880033003300880088,0x10001000400040000000000000000,0xc300000000000000c30000,0x220033008800880022003300880088,0x33003300cc00cc0033002200cc0088,0x1010000000000000000000001010,0x400000000400000040000000040]
def wb49 : Array (BitVec 128) := #[0x100001000000000010000100,0xa000000500000,0x400000000040000040000000004,0x8800000088,0x200020000000000020002,0xffff0000cccc0000ffff0000cccc,0x22000000000000000000000022,0x3000003000000000000000000,0x20000000100000002000000010000,0x11001100000000,0x20220200000,0x80000800800008,0x8000000400000000800000040,0x500000000050000000000000000,0xc000c00,0x880000004400]
def wb50 : Array (BitVec 128) := #[0x202000000000000000000000808,0x30000000000000003000000000000,0xa00000005000000,0x3000300c000c00000000000000000,0xa000a00050005000a000a00000000,0x1100000000000000000000001100,0x22000000000000000000000088,0x30000000000000000000000030,0x11000000000000440000000000,0x10000000100000400000004000,0x202000004040,0x82820000000000008282,0xc030000,0x303003030000000000000000,0x11000000000000008800000000,0x10000000100000008000000080]
def wb51 : Array (BitVec 128) := #[0x333300000000000033330000,0xf000000f00000000a000000a0,0x2000200000000000200020000,0x90000900000000,0x2000008000000000200000800,0xfff00000fff0,0x3030000030300000c0000000c00,0xff00ff00ff0000,0xff00ff00f000f000ff00ff00f000f0,0xff000000ff000000ee000000ee,0xff00ee00ff00ee00ff00ee00ff00ee,0xff00ee00ff00ee,0x550055005500550044004400440044,0x8822,0x30030000000,0xfafa0000fafa]
def wb52 : Array (BitVec 128) := #[0x480048004800480058005800580058,0x8020000000000000802,0x3000000c00000000000000000,0x3200000032000000c8000000c8,0x2200002200000000,0x33223322,0x5050505050505050000000000000000,0x550044005500440055004400550044,0xfcfcfcfc00000000fcfcfcfc00000000,0xffffffffffffffffffffffffaaaaaaaa,0x55555555555555554444444444444444,0xeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0,0xaaaaaaaa00000000aaaaaaaa,0x5555000055000000555500005500,0xfafafafafafafafa,0x8000000040000000800000004]
def wb53 : Array (BitVec 128) := #[0xff000000aa000000ff000000aa,0x2222222222222222,0xffff0000ffff0000fff00000fff0,0x5555000055550000555000005550,0x808000004040,0x550000000000000000,0xffff0000ffff0000fafa0000fafa,0xc030c030000000000000000,0x2222000000000000000000008888,0x5a0048005a0048,0xf0f00000f0f00000f0000000f00,0x3030000c0c00000000000000000,0x3000000c000000003000000c000,0x303000000000000030300000,0x300003000000000030000300,0x2020000010100000]
def wb54 : Array (BitVec 128) := #[0x2222000000000000000000002222,0x2000208000800,0xc030000000000000c030000,0x55000000550000,0x33000000cc0000002200000088,0xc300000000000000c300,0x300030c000c000000000000000000,0xc000000000000000c0,0xa000a000500050000000000000000,0x32323232,0xa0a0a0a050505050a0a0a0a05050000,0x333300000000,0x80008004000400008000800400040,0x33333333000000000000000032323232,0x202000080800000020200008080,0x50505050000000004040404]
def wb55 : Array (BitVec 128) := #[0x30000003000,0x100000040000000010000004000,0xa0a0a0a050505050a0a0a0a04040404,0xa000000050000000a000000050000,0x20002080008000002000208000800,0x300000c000000000000000000,0x101000040400000000000000000,0x80008000400040008000800040004,0x5a0000005a0000004800000048,0xf0f00000f0f00000a0a00000a0a,0x80000800400004,0xff00ff00ff00ff00ee00ee00ee00ee,0x1111000011110000000000000000,0x10001040004000000000000000000,0x300030000000000000000,0x50000000000000000500000000]
def wb56 : Array (BitVec 128) := #[0x50000a00000000,0x401000004010,0x3000000000000000c00,0x8888,0xc0c0000000000000c0c0,0xc30000000000000000,0x33000000330000,0x882200000000,0x802080200000000,0x220011000000,0x41410000000000000000,0x2002000000000000200200000,0x3003000000000000000000000,0x300000000000000000000000c0,0x440000004400,0x40000000400000000800000008]
def wb57 : Array (BitVec 128) := #[0x1200000000000000120000,0x3c00,0x1010000000000000000010100000,0xf0f0000f0f00000000f00000000,0x202010100000,0x2000002000000000200000200,0x41000000000000004100,0x3000300000000000000000000,0x20200008080,0x820082,0x8282,0x3000000c000,0x40000400400004,0xff000000ff000000ff00000000,0x80200802,0x9000000090]
def wb58 : Array (BitVec 128) := #[0xc000c00000000000c000c0,0x330000000000000000000000cc00,0x10000000100000001000000010,0x33333333000000000000000033223322,0x2828,0x3000030000000000,0x2020000000000000202,0x300000000000000000000000300,0x20200202,0x20200002020,0x220000001100,0x8000804000400,0x1400140000000000000000,0x82008200000000,0x303000003030000080800000808,0xc300]
def wb59 : Array (BitVec 128) := #[0x20200808,0x3333000033330000888800008888,0x101000000000000010100000,0x9900000000,0x202000001010,0xc030,0x22000000000022,0x3030303000000000000000003020302,0x3300c0003300c0,0x828000004000,0x30303030303030303232323232323232,0xf0000000f0000000a0000000a,0x3030020230300202,0xaa00aa00440044,0x330033000000000000000000220022,0x300033000000000000000000300032]
def wb60 : Array (BitVec 128) := #[0xd0d00c0c,0xaa00aa00500050,0x55555050,0xe0e0e0e0e0e0e0e,0x8a8a8a8a44444444,0x8a8a00004444,0xa0a0a0a00000000,0x2020202010101010202020200000000,0xf0000a00f0000a,0xf0f00c0c,0x80a080a04050405080a080a04040404,0x2020202020202020202020202020202,0xa0a0000050500000a0a00000000,0xaaaaaaaa55555555,0x55445544,0x2222222210101010]
def wb61 : Array (BitVec 128) := #[0x2020002010100010202000201010000,0xaaaaa0a000000000,0xf0f0f0e000000000e0e0a00,0x5a005a005a004a005a0058004a0000,0x30003000c000c00030000000c0000,0x2222222211110000,0x55555500,0xa000a0a05000500,0x111111110000000011110000,0x555555550000000055550000,0xaa00000000,0xffffffffffffffff2222222222222222,0x5400a8004400a0,0x2222222211001100,0xaa22aa2255005500,0x332200003322]
def wb62 : Array (BitVec 128) := #[0x5454000054540000545400005454,0xaa00aa00550000,0xfe00fc00ee00a0,0x111111110000000000000000,0xf0a0000000000000f0a,0xff00ff00ff00ff,0xaa00aa,0x33002200330022,0x555000005550,0x22000000220000002200000022,0x33000000330000002200000022,0x3333000033330000c8c80000c8c8,0x302303000000000020030200000,0x22002200220022,0xfe000000ee000000fc000000a0,0x88aa88aa44444444]
def wb63 : Array (BitVec 128) := #[0xaaaa00005500,0x2020202010101010202020201010000,0x5050040450500404,0xa0a0a0a,0xfff0fff0,0xfa000000fa,0x33003333000000000000000033003322,0xe0e00000e0e,0xf0000000f0,0x300000c000000000300000c00,0x5a005a005a0000,0x50500000,0x3332000033220000323000003220,0xff00ee0000000000ee00a0,0xaaaaaa0000000000,0xaaaa0a0a55550000]
def wb64 : Array (BitVec 128) := #[0xff00ff0000000000ff00ff,0x5555000055550000555500000000,0xff00ff00aa00aa,0xe0e00000e0e00000,0x3300330000000000330000,0xff00ff0000000000ff0000,0x555544440000000055554444,0xa000a00500040000a000800400000,0xaaaaaaa854445000,0xffee000000000000faa0,0xaaaa00000000,0x555555550000000044444444,0xffff000000000000ffff,0xf0f00f00,0x3000000030000,0xff00ff00ff00ff00ff00ff00ff00ff]
def wb65 : Array (BitVec 128) := #[0x3333000033330000333300003333,0xf0f00000f00,0xc0f00c0cc0f00c0c,0x54545454545454545454545454545454,0xf0f0f0f0f0f0f0f000000000c0c0c0c,0xf0f0000000000000f0000000000,0xffffffffffffffff0e0e0e0e0e0e0e0e,0x550054005500440054005400440000,0xc0f00c0c,0x550055005500550055005500550055,0xaa88aa8800000000,0x3030000030300000,0x3333000033220000cccc0000cc88,0x330032003300220032003000220020,0xffff0000ffff,0x330033003300330033003300330033]
def wb66 : Array (BitVec 128) := #[0xb0b00a0ab0b00a0a,0x50050000500500,0xcc880000cc88,0xffaa000000000000ffaa,0x3300000033000000c8000000c8,0xa000a05000500,0x33000000880000003300000088,0x333333000000,0x33003000cc00c0,0x222010000000,0x5050050550500000,0xf0f00000f0000000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,0xf0000f00f00000,0xffffffffffffffffffffffffffffffff,0xa0000a00f0000a]
def wb67 : Array (BitVec 128) := #[0xa0a00a0af0f00a0a,0x55004400550044,0xf00000,0x5500aa00550000,0x3030030310100000,0xf0e0000f0e000000f0e0000f0e0,0x33333333333333333333333333333333,0x5555000055550000555500005555,0x3300000000,0xf000f00f00000,0xf0f0000000000000a0a00000000,0xa0a0a0a0a0a0a0a0,0x303303000000000030330300000,0xff00fe00ff00ee00fe00fc00ee00a0,0xf0f00000,0x222200004444]
def wb68 : Array (BitVec 128) := #[0xf000f0f000000,0xa200a200500050,0x110011004400440011001000440040,0x33003300cc00cc0033003000cc00c0,0xa0a00000000,0x33000000cc00000033000000cc,0xf0e00000f0e00000e0c00000a00,0xf0f00000f0f00000f0f00000f0f,0x22002200000000,0xff000000ff000000ff000000ff,0xa000000050000000a00000000,0x5a005a005a005a0000001000000010,0xf0f00a0a,0x555555440000000054445000,0x54545454,0xfefefefcfeeefaa0]
def wb69 : Array (BitVec 128) := #[0xf0f00000a0a00000,0x5a0000005a0000005a0010005a0010,0x555555550000000055555555,0x202020200000000,0x3030030330300000,0x1400140000000000140014,0xffffffffffffffff,0xeeeeeeee00000000eeeeeeee,0x500050005000500040004000400040,0x5050000050500000,0x3820,0x1111000011000000444400004400,0xb0000a00b0000a,0xf000e000f000e000e000c000e0000,0x55000000550000550000000000,0x10000000400040000000000040000]
def wb70 : Array (BitVec 128) := #[0x3333000033330000ccc00000ccc0,0xf0000c00f0000c,0x505000050500000050500000000,0xf000f000f000f000f000f000f000f,0x55000000550000004400000044,0x540000005400000054000000540,0x30000000300000,0x100000001000000010000000100,0x120012001200120012001200120000,0x5554000055440000545400005000,0x500040005000400050004000500040,0x3322000000000000cc88,0xfa00fa,0xfc000000fc000000fc000000fc,0x5000000000000000500000000,0x33003300cc00cc0000001100000000]
def wb71 : Array (BitVec 128) := #[0xf0f0f0e0f0f0f0e0e0e0e0c0e0e0a00,0xa0a0000050500000a0a00000404,0x33000000cc00000033001100cc0000,0xa8a8a8a800000000,0x303000000000000000000000c0c,0xff003300ff003300ff003000ff0030,0x100000040400000000000004000,0x50000000400000000400000000,0x1110000000000000000000001000,0x330033000000000033000000000000,0x32000000000000000000000080,0x32000000000000000000000020,0x300030c000c00000300030c000c00,0x10000000000000440000004000,0x33000000000000000000000033,0xf0f00f0ff0f00f0f]
def wb72 : Array (BitVec 128) := #[0x101101000000000010110100000,0xffffffff,0xa000000400000000800000000,0xa000000040000000800000000,0x50000000500000000a0000000a,0x3003000000000000300300000,0xaaaa00004444,0x3000300000000000300030000,0x10008800000080,0x2200002010000000,0x5000050050500500,0x9800000080,0x302000000000000000000000800,0x10001004000400001000100400040,0x303000000000000000000000202,0x300030000000000030003]
def wb73 : Array (BitVec 128) := #[0x10001000400040001000100040004,0xf000000f00000000f000000f0,0x20002000100010002000200000000,0x828200004141,0x500050005000500050000000500000,0x500000000400000040000000000,0x500000000500000050000000050,0x3333000033330000020200000202,0x330000000000cc,0x1110111100000000101010000000,0xa000a00500050,0xf000f000f000f000f0000000f0000,0x302000000000000000000000200,0x202000001000000020000000000,0x3000030000000000300003,0x323032220000]
def wb74 : Array (BitVec 128) := #[0x3333000000000000000000003333,0x1111110000000000111111000000,0x32000000cc0000003000000080,0xc0200800,0x10001040004000001000104000400,0x222211110000,0x55000000550000550000005500,0x30330300000,0xf000f0f000f00,0x2000300000000000000020000,0xf0f00f0f00f00000,0x33333332333333223232323032223220,0xf0f00000a0a,0x222000001000,0x504000050400000050400005040,0x330033000000000000000000320032]
def wb75 : Array (BitVec 128) := #[0xf000f00f000f0,0x300020c000c00000200000c000800,0xc300c30000000000c300c3,0x2222020211110000,0x33003200cc00cc0032003000cc0080,0x330022000000000033002200000000,0x90800800,0x30300303,0x202000001010000020200000101,0x3020000000000000800,0xa000a00050005000a000a00050005,0x100101000000000000010000000,0xe0e00000e0e00000e0e00000e0e,0x2000003000000000000000200,0xfffffffeffffffeefefefefcfeeefaa0,0x3000000030000000000000000]
def wb76 : Array (BitVec 128) := #[0x1111000011110000444400004444,0x802080004000000,0x5a0000005a0000005a00000000,0xa020a0205000500,0x50005050000000005000505000000,0x303000000000000000000000303,0x300030c000c00,0x10000004000400000000000400000,0xc030000000000000c03,0x32003000cc0080,0x50000500500005,0x41410000000000004141,0x33003300880088,0x2000000c00080,0x302000030200000030200003020,0xa000a00050005]
def wb77 : Array (BitVec 128) := #[0x3030000000000000c0c,0x333333220000000032223220,0x330030003300300033003000330030,0xafae0000afae0000afae0000afae,0xffff0000aaaa,0xff000000ff000000ffff0000ffaa,0xffff0000ffaa0000ffff0000ffaa,0x55000000550000005000000050,0x550055005500550055005500000000,0xff005500ff005500ff005500ff0000,0xff00ff00ff00ff00ff00ff00ff0000,0x550055005500000055005500550000,0xff00ff00ff00ff0055005500550000,0x330033003300330030003000300030,0xf0c00000f0c00000f0c00000f0c,0xff00ff00ff00ff0033003000330030]
def wb78 : Array (BitVec 128) := #[0xee000000ee,0x44004400440044,0x1110000011000000444400004000,0x3000020000200000,0x441000004000,0x5a0000004a0000005800000000,0x550000005400000045000000000,0x1111000000000000000011110000,0x330000000000000000000000cc,0x5400000044000000a8000000a0,0xfa00fa00fa00fa,0x55555555555555555050505050505050,0xfcfcfcfcfcfcfcfc,0xf0f0f0f0f0f0f0f0fafafafafafafafa,0xcccccccccccccccceeeeeeeeeeeeeeee,0xaaaaaaaa00000000aaaaaaaa00000000]
def wb79 : Array (BitVec 128) := #[0xffffffffffffffffcececececececece,0xffff0000ffff0000cece0000cece,0xcececececececececececececececece,0xdddddddd00000000dddddddd00000000,0xffffffff22222222ffffffff22222222,0x5050505050505050,0x5500000055000000aa000000aa,0xffa0ffa0ffa0ffa0,0xf0f0f0f0f0f0f0f0f0f0f0f00000000,0xb0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a,0xb000b000b000b000a000a000a000a,0xd0d0d0d0d0d0d0d0c0c0c0c0c0c0c0c,0x11111111111111111010101010101010,0x22222222323232322222222232323232,0x55555555000000005555555500000000,0x33333333333333330202020202020202]
def wb80 : Array (BitVec 128) := #[0x3232323232323232,0xa0a0a0a050505040a0a0a0804040000,0xccc00000ccc0,0x333300000000000000000000cccc,0x30303333000000000000000030303232,0x3000200c000c00002000000c00080,0x302000000000000020000000000,0xfc00fc00fc00fc,0x3030030300300000,0xa000000500000000a00000050,0x3030000c0c0000003030000c0c0,0x303003020000000030200200,0x303003030000000030300303,0x5a005a005a005a,0x3322000033220000332200003322,0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2]
def wb81 : Array (BitVec 128) := #[0xc030c03000000000c030c03,0x10000000000000008800000080,0xdd00dd00dd00dd00dd00cc00dd00cc,0xc3c3000000000000c3c3,0x11008800110088,0x5a0058004a0000,0x30002000000000000000000020000,0x20002000100000002000000000000,0x20002000100010002000200010001,0xc20080,0x3300000033000000cc000000cc,0x3030303030303030000000000000000,0xf000000f00000000f050000f000,0x5a005a005a005a005a005a005a0000,0xf0a0000000000000f0a00000000,0x3030303000000000000000002020202]
def wb82 : Array (BitVec 128) := #[0x33003300cc00cc,0x500000000040000040000000000,0xe000000e00000000c000000a0,0xfffe0000ffee0000fefc0000faa0,0x2003000000000000000200000,0x3000300c000c0,0x5a0000005a0000005a0000005a,0x441100004411,0xf0c00000f0c00000,0xf0000f00f0f00f00,0x550000005500000055000000550,0xe000c00e000a0,0x54000000440000540000005000,0x50000000500000000500000005,0xa000a00500050000a000a00500050,0xe000c0e000a00]
def wb83 : Array (BitVec 128) := #[0x333333330000,0x33000000000033,0x5000040000400000,0xf0e0000f0e0,0x1110000000000000000010000000,0x30003000000000000000000030003,0x3020000000000000200,0xaa00aaaa55005500,0x5050505050505050404040404040404,0xf0300f00f0300f00,0xc300000000000000c3,0xc20000000000000080,0x5000050000500005,0x200000c000000000000000800,0x3332000000000000000000003220,0xf000000f00000000f00000000]
def wb84 : Array (BitVec 128) := #[0x55550000000000004444,0xc0300c03,0x32000000000080,0x2000000c00000000000000080,0x505000050500000050500005050,0x3020000c0c0000002000000c080,0xf0f00000f0f00000fffa0000fffa,0x300020000000000020000,0x2200002211000011,0xa00000a05000005,0x333333330000000033333333,0xc3c3,0x505000005050,0x20000003020,0xaa00aa00000000,0xc020800]
def wb85 : Array (BitVec 128) := #[0xa2a2a2a250505050,0x2020020210100101,0x2020020010000000,0x2000000c080,0x3000003000000000300000300,0x500040000000000040000,0xf0000000f0000000000000000,0x3c3c,0xffaaffaa,0x1400040000000000040000,0x4010040140100401,0x4010040040000000,0xa000a00050004000a000800040000,0x101000040400000010100004040,0xd0d00c0cd0d00c0c,0xe000000e00000000e000000e0]
def wb86 : Array (BitVec 128) := #[0xf0f0000f0f000000f0f0000f0f0,0x55550000000000000000,0x505000005050000000000000000,0x3333000033330000cccc0000cccc,0x3332000033220000cccc0000c880,0xa0000a00500005,0xa0a0a0a050505050a0a0a0a05050505,0x550000,0x33003300cc00cc0033003300cc00cc,0x5a005a005a005a005a005a005a005a,0x58000000580000005800000058,0x5000400000000000400000,0x33333333000000000000000033333333,0x1010000010100000,0x33333332000000000000000032223220,0xaaaa00aa55550000]
def wb87 : Array (BitVec 128) := #[0x505000005050000050000000500,0x330033000000000022002200000000,0xfeeefaa0,0x101001010000000010100101,0xffff0000ff00,0x5050050050500500,0xfefc0000faa0,0x1111000044440000111100004444,0x5500000055000000aa00000000,0x500050000000000050005,0x1200020000000000020000,0xf0a0f0a,0x3000020000000000200000,0xc300c20000000000c20080,0xf0000000f00000,0x101001000000000010000000]
def wb88 : Array (BitVec 128) := #[0xaaaa0000aaaa0000ffff0000ffaa,0x3000000c000000003000000c0,0xf0f0f0f000000000f0f0f0f,0xc8c80000c8c8,0x1110000044440000101000004000,0xc880,0xf0c00000f0c,0x3000303000000000000000003000302,0x1111111100000000111111110000,0x50005050005000005000505000500,0x50004050005000004000404000000,0xbb00bb00bb00bb00bb00aa00bb00aa,0x5500aa005500aa,0xf0f00e0cf0e00a00,0x11000000110000008800000088,0x802080204010401]
def wb89 : Array (BitVec 128) := #[0x33000000000000000000000022,0x82008200410041,0x5000500000000000500050,0x3030000030200000c0c00000c08,0xc280,0x80a000004050000080a00000404,0x41400000000000004000,0x20030200000,0x3220,0xaaaa00005050,0xa000804000000,0x882200004411,0x50000400400000,0x33333333222222223333333322222222,0x9900000099,0x3000300c000c00003000300c000c0]
def wb90 : Array (BitVec 128) := #[0xa000800400000,0x50000000400000000800000000,0xffee0000ffee0000ffee0000ffee,0xffff0000ffff0000ffff0000ffff,0xa0a0aaaa50505050,0xc300c3,0xa0a000a050500050a0a000a05050000,0xc3c2000000000000c280,0xcc33,0x3030000c0c0,0x30300c0c,0x30200200,0x82008000400000,0x44000000440000004400000044,0xf0e0000f0e000000e0c0000f0a0,0x11000000110000440000004400]
def wb91 : Array (BitVec 128) := #[0xa000800040000,0x1111000000000000000000001111,0x5a005a00000000005a0000,0xf0f00f0f50500000,0x90900909,0x3300cc003300cc,0xa0000800400000,0xc820,0x3030000000000000303,0x101000001010000000000000000,0x3200000022000000cc00000080,0x88aa00004444,0x500000000050000050000000005,0x1200120000000000120012,0x3333,0x3300000022000000cc00000088]
def wb92 : Array (BitVec 128) := #[0x882000004000,0x1111000011110000444000004440,0x33000000cc00000030000000c0,0x3200cc00220080,0x50000800400000,0x50040000400000,0xa0a0a0a05000500,0x10000040004000000000004000000,0x504000050400000040400005000,0xa0a0000a0a000000a0f0000a0a0,0x90000900900009,0x90000800800000,0xa00000804000000,0x2222002211110000,0xa0a0a0a0a0a0a0a,0x3030030030300300]
def wb93 : Array (BitVec 128) := #[0x222000004000,0xa000aa00500050,0x50000a0050000a,0xc030c02000000000c020800,0x50005000500050005000000050000,0x58005800580058,0x5010050050100500,0xc020000000000000800,0x2222222200000000,0xcccc,0x30002000000000002000000000000,0x30300003030,0x32000000000020,0x1111000044000000111100004400,0xfafafafa,0xbbbbbbbbbbbbbbbbbabababababababa]
def wb94 : Array (BitVec 128) := #[0x333200000000000000000000c880,0x200000c000800,0xffff0000ffff00000f0a00000f0a,0x3000030000300003,0xc030c03,0xff00ff00ff00ff00ff00f000ff00f0,0x30200800,0xff0e0000ff0e0000ff0e0000ff0e,0xffffffff00000000f0f0f0f0,0xa000000050000000a00000005,0x222200001111]
def wordsGet (i : Nat) : Option (BitVec 128) :=
 (if i<496 then (if i<184 then (if i<88 then (if i<40 then (if i<16 then (if i<8 then wb0[i]? else wb1[i-8]?) else (if i<24 then wb2[i-16]? else (if i<32 then wb3[i-24]? else wb4[i-32]?))) else (if i<64 then (if i<48 then wb5[i-40]? else (if i<56 then wb6[i-48]? else wb7[i-56]?)) else (if i<72 then wb8[i-64]? else (if i<80 then wb9[i-72]? else wb10[i-80]?)))) else (if i<136 then (if i<112 then (if i<96 then wb11[i-88]? else (if i<104 then wb12[i-96]? else wb13[i-104]?)) else (if i<120 then wb14[i-112]? else (if i<128 then wb15[i-120]? else wb16[i-128]?))) else (if i<160 then (if i<144 then wb17[i-136]? else (if i<152 then wb18[i-144]? else wb19[i-152]?)) else (if i<168 then wb20[i-160]? else (if i<176 then wb21[i-168]? else wb22[i-176]?))))) else (if i<304 then (if i<232 then (if i<208 then (if i<192 then wb23[i-184]? else (if i<200 then wb24[i-192]? else wb25[i-200]?)) else (if i<216 then wb26[i-208]? else (if i<224 then wb27[i-216]? else wb28[i-224]?))) else (if i<256 then (if i<240 then wb29[i-232]? else (if i<248 then wb30[i-240]? else wb31[i-248]?)) else (if i<272 then wb32[i-256]? else (if i<288 then wb33[i-272]? else wb34[i-288]?)))) else (if i<400 then (if i<352 then (if i<320 then wb35[i-304]? else (if i<336 then wb36[i-320]? else wb37[i-336]?)) else (if i<368 then wb38[i-352]? else (if i<384 then wb39[i-368]? else wb40[i-384]?))) else (if i<448 then (if i<416 then wb41[i-400]? else (if i<432 then wb42[i-416]? else wb43[i-432]?)) else (if i<464 then wb44[i-448]? else (if i<480 then wb45[i-464]? else wb46[i-480]?)))))) else (if i<880 then (if i<688 then (if i<592 then (if i<544 then (if i<512 then wb47[i-496]? else (if i<528 then wb48[i-512]? else wb49[i-528]?)) else (if i<560 then wb50[i-544]? else (if i<576 then wb51[i-560]? else wb52[i-576]?))) else (if i<640 then (if i<608 then wb53[i-592]? else (if i<624 then wb54[i-608]? else wb55[i-624]?)) else (if i<656 then wb56[i-640]? else (if i<672 then wb57[i-656]? else wb58[i-672]?)))) else (if i<784 then (if i<736 then (if i<704 then wb59[i-688]? else (if i<720 then wb60[i-704]? else wb61[i-720]?)) else (if i<752 then wb62[i-736]? else (if i<768 then wb63[i-752]? else wb64[i-768]?))) else (if i<832 then (if i<800 then wb65[i-784]? else (if i<816 then wb66[i-800]? else wb67[i-816]?)) else (if i<848 then wb68[i-832]? else (if i<864 then wb69[i-848]? else wb70[i-864]?))))) else (if i<1072 then (if i<976 then (if i<928 then (if i<896 then wb71[i-880]? else (if i<912 then wb72[i-896]? else wb73[i-912]?)) else (if i<944 then wb74[i-928]? else (if i<960 then wb75[i-944]? else wb76[i-960]?))) else (if i<1024 then (if i<992 then wb77[i-976]? else (if i<1008 then wb78[i-992]? else wb79[i-1008]?)) else (if i<1040 then wb80[i-1024]? else (if i<1056 then wb81[i-1040]? else wb82[i-1056]?)))) else (if i<1168 then (if i<1120 then (if i<1088 then wb83[i-1072]? else (if i<1104 then wb84[i-1088]? else wb85[i-1104]?)) else (if i<1136 then wb86[i-1120]? else (if i<1152 then wb87[i-1136]? else wb88[i-1152]?))) else (if i<1216 then (if i<1184 then wb89[i-1168]? else (if i<1200 then wb90[i-1184]? else wb91[i-1200]?)) else (if i<1232 then wb92[i-1216]? else (if i<1248 then wb93[i-1232]? else wb94[i-1248]?)))))))
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
def q (xs : List Nat) : List (BitVec 128) := xs.map w
def n (v k : Nat) (xs : List Nat) (h : Nat) : Node := ⟨v,k,xs.map w,h⟩
def lb0 : Array Nat := #[17416,4612,2564,8708]
def lb1 : Array Nat := #[33284,18052,17536,2576]
def lb2 : Array Nat := #[9280,4114,18448,6160]
def lb3 : Array Nat := #[3608,9224,17932,6176]
def lb4 : Array Nat := #[4640,3596,33800,4306]
def lb5 : Array Nat := #[33536,35864,21124,18560]
def lb6 : Array Nat := #[11344,51584,5644,34048]
def lb7 : Array Nat := #[25220,8768,37120,41216]
def lb8 : Array Nat := #[26704,49796,5672,11288]
def lb9 : Array Nat := #[51472,21544,14416,36896]
def lb10 : Array Nat := #[41024,17540,4098,7208]
def lb11 : Array Nat := #[50048,36112,7192,21152]
def lb12 : Array Nat := #[4190,13352,21664,2692]
def lb13 : Array Nat := #[26816,33292,10832,9284]
def lb14 : Array Nat := #[4270,19076,4614,6188]
def lb15 : Array Nat := #[4386,18456,17928,4618]
def lb16 : Array Nat := #[57728,25280,4426,9256]
def lb17 : Array Nat := #[43088,8784,4290,34316]
def lb18 : Array Nat := #[53632,34052,4518,35600]
def lb19 : Array Nat := #[4214,4586,53408,43280]
def lb20 : Array Nat := #[14432,57536,10756,4126]
def lb21 : Array Nat := #[33412,13408,17432,4158]
def lb22 : Array Nat := #[4294,18564,21024,49668]
def lb23 : Array Nat := #[4630,4146,36904,4142]
def lb24 : Array Nat := #[4406,4594,2572,25152]
def lb25 : Array Nat := #[9740,8836,4566,4554]
def lb26 : Array Nat := #[9240,4334,4350,11272]
def lb27 : Array Nat := #[4654,4620,33552,18960]
def lb28 : Array Nat := #[4274,4622,4574,4638]
def lb29 : Array Nat := #[5571118,9408,17420,8716]
def lb30 : Array Nat := #[19480,4642,4740,4570]
def lb31 : Array Nat := #[4374,4658,14368,4358]
def lb32 : Array Nat := #[4510,4286,4590,49920,4662,17532,6168,4626,17448,6304,39184,4526,4378,4494,51216,3716]
def lb33 : Array Nat := #[5505482,4634,4502,6184,37928,17944,4522,4598,5571122,4606,34176,26752,33816,33832,17792,4562]
def lb34 : Array Nat := #[5308978,4538,5374518,18572,4602,9808,18512,5308974,2584,4610,9228,4578,18704,53280,6357550,6619694]
def lb35 : Array Nat := #[5575214,50560,17960,4422,4530,21088,37136,4118,6224,5308914,4266,41152,7936807462,6554158,5505582,33804]
def lb36 : Array Nat := #[6558254,10884,4490,4486,5505546,4398,5513738,7936807466,6423094,5308938,4715581990,4582,4514,6619698,5509578,19024]
def lb37 : Array Nat := #[4506,9920,37024,10764,2832,19992,22056,11788,51280,5439986,5439982,4715581994,5444082,4314,6416,6558258]
def lb38 : Array Nat := #[14496,4206,4122,5505550,5636,4170,18056,11304,5571110,29280,4546,6357554,12896,5571126,3588,5374446]
def lb39 : Array Nat := #[35460,15400,5439970,5378614,4194,27268,27216,6788,11456,5448174,22688,5509682,4218,5579302,5777916458,6619686]
def lb40 : Array Nat := #[9752,5571114,5575218,25792,5587506,5505566,4498,6423078,7602726,6554150,5378598,7610918,5374474,5308906,5505574,7606822]
def lb41 : Array Nat := #[5579306,4461106,53344,7406046,5505586,6636070,4456998,7924417062,5587494,5509678,25184,5705368102,6357542,5508235814,6558174,4354]
def lb42 : Array Nat := #[5646717478,7537034,5374506,5714018854,4338,5722415654,5706416678,5587502,5509670,4282,5713826342,4461102,5513766,34436,3604,7928611370]
def lb43 : Array Nat := #[5438243366,7200,6240,7405974,5374502,7406126,30880,19840,6357546,5378602,6636074,5642523174,5508235818,6554154,6423082,5642523178]
def lb44 : Array Nat := #[8728,5505578,4646,6619690,7328,7610922,5575206,7672366,7606826,7668270,7672370,4457002,7602730,5646717482,5705368106,9800]
def lb45 : Array Nat := #[5509674,5722346026,5722411558,14376,7924425254,33532,5440018,4210,5646844454,5722341926,5722341930,5764,5374478,7184,5709562406,4342]
def lb46 : Array Nat := #[5509642,5513770,5438177834,5713822246,11340,5722415658,5308966,36224,5438243370,5575222,5575210,5308970,5509654,5505510,5587498,5443998]
def lb47 : Array Nat := #[6357558,5713826346,7928349226,5517838,5440010,18592,5638259242,7471522,49676,5709562410,5722411562,34576,4154,5378570,7941001782,5308926]
def lb48 : Array Nat := #[6492690,7940932134,17664,4648,2640,7602734,5781914150,7928615462,5517850,5517834,6492686,33304,7220,6496666,45152,8720,17600,33920,5505518,5308982,5517810,7920226854,7405998,5638324778,4534,5777916454,5638324774,41040,5777981990,7937008166,5646844458,5777785382]
def lb49 : Array Nat := #[5722346022,5794562598,5713822250,7928611366,4650,5782176294,7941001766,5714018858,5706416682,5794497062,5374494,9312,6623790,37148,5517794,5513714,5448178,4182,5378546,5781914154,6492702,6208,7940997674,5439930,2688,13504,21032,7924220458,4130,7920230954,5793645094,7602634]
def lb50 : Array Nat := #[6492698,5505494,7920030250,18968,10828,7406134,5517806,5513758,5782176298,6864044582,36116,7928349222,5777785386,5505522,4470,13376,5440030,6496690,5513762,11856,4106,5709824558,4390,5793645098,6492638,11328,4162,34328,57408,7471670,36960,5509606]
def lb51 : Array Nat := #[5794562602,7924425258,7684658,5439954,7936737834,6627894,7406090,6623794,6272,21512,38272,37248,7602646,11276,4454,7924417066,7924220454,6400,5439990,5513742,4166,15440,5448182,5517818,5709627942,7475766,39072,4418,7941001770,5579318,5790302762,33296]
def lb52 : Array Nat := #[7606730,41344,7212,7541202,43392,26756,5378582,34688,5444090,5505570,5790302758,25168,6554058,5448186,5509598,7541210,36096,11348,7471598,20100,7920030246,42176,6554086,29316,21632,43264,7928615466,4636,18048,6357490,30800,14444]
def lb53 : Array Nat := #[7940997670,18304,5705368114,5709627946,33924,4434,7602702,51224,21888,5308886,7541150,6357502,33288,22148,7920230950,5374482,7668274,17568,8712,5505490,5710676518,5513754,9344,21528,5444078,6554142,5509650,7920226858,4198,5374498,5664,5517786]
def lb54 : Array Nat := #[3600,7924417070,4736,34064,9276,6423022,4322,7406066,26648,4330,4719776310,13412,6864044586,41276,9860,5513718,4366,5374442,3856,6488546,5777981994,3664,7936737830,5378538,5378542,18624,5378554,6496750,5714018870,7406130,7924417074,6558154]
def lb55 : Array Nat := #[7676470,5308822,9296,5777982006,5308918,4394,2560,5378550,9856,4522550,6427190,2816,4362,8800,51332,20996,5505526,5509626,43340,6816,5448202,26784,4278,5781127718,5444106,5308902,3712,6492658,5505530,5517814,7937008170,7614962]
def lb56 : Array Nat := #[7440,5517782,3624,5509634,13320,4346,5776933418,38180,7940932138,5444086,6488566,5713826358,5505502,4410,5439958,19088,53288,7861436942,5308882,4414,5448090,5794497070,7537134,5439966,5509614,5793448494,41056,9472,4478,5668,5794497066,7424]
def lb57 : Array Nat := #[61536,8832,35848,5308942,6357514,4222,35852,7537142,6488562,5777916466,4370,2592,59472,6496754,14352,19588,5777785398,25100,4326,7545326,25092,5505562,18112,7471626,5513722,7861436958,17936,4310,7475698,50044,6357522,2125]
def lb58 : Array Nat := #[5706678830,1577,2297,7541234,7537122,34044,7937004078,41232,5705568806,53504,6357482,5509658,5509590,5713756714,5509586,4150,18568,5505538,5374370,6554162,7602738,2253,6636082,5308954,7940932142,4298,38144,6423018,42368,7924220470,9248,5509594]
def lb59 : Array Nat := #[7606782,1353,5517790,8764,6488526,5709632054,6928,5444054,26640,49936,7537162,19728,5440014,50200,4457010,1861,3305,4382,2761,5705572906,2833,3365,7920226866,2781,2793,5513750,5308934,6488558,3225,8960,4699001390,7537138]
def lb60 : Array Nat := #[2045,53520,21668,6619702,5509630,33664,4456906,5509638,8896,7614970,1157,41744,3257,51328,7920030262,4318,5505554,1393,2069,5851155857962,649,1573,5705433642,1657,1637,5374326,5777982002,1845,1609,18816,1369,37088]
def lb61 : Array Nat := #[3341,1513,1669,2317,6357470,6423058,17952,4186,1453,3229,6427146,5308890,1729,1593,2273,1385,57440,3840,1425,5705433638,11536,3309,3233,4402,3265,5722210854,4302,5505506,5308946,769,3277,3289]
def lb62 : Array Nat := #[3221,3313,3317,5374418,1185,5374422,3361,6558182,3369,6864044594,2333,7471634,9744,1333,6423050,2289,4049,5793645106,5722341938,7852990958,1997,2041,1241,5851155857958,1033,2285,4608,5505542,4457006,6700,33312,5308958]
def lb63 : Array Nat := #[1129,5448206,1125,6636078,2177,6566394,2149,5439950,2161,4880497705518,2241,6566410,1113,5374450,3865,1097,4550,8200234795558,6554130,4558,2081,1161,2057,3385,5713756710,3437,1145,2137,4430,5646647850,953,7940932146]
def lb64 : Array Nat := #[7936737842,4442,5642519078,3885,3533,2121,7861440970,3841,2765,2245,7606834,7537146,4768,1825,7475722,1857,1873,5517778,7406078,5378574,2777,2797,2329,2809,1337,2829,2853,4395474,2881,8200234795562,1745,33824]
def lb65 : Array Nat := #[57424,869,7545366,4134,625,10880,6357462,5705437734,2097,709,913,7920226862,7537082,7606830,5509662,6427114,1937,5448218,2937,2353,2949,2349,5513694,5505498,17680,5513690,3029,7865631234,3837,1921,3049,1981]
def lb66 : Array Nat := #[5308874,5705437738,6562314,7606810,2925,6423062,7668278,2981,2869,11024,2897,1441,7610890,1925,1901,5378526,5517854,3213,1457,941,7471630,877,7861371382,6357478,7610902,1481,5642519082,17516,5709562418,921,2109,1469]
def lb67 : Array Nat := #[34432,3693,17472,14464,1041,2305,6566354,2265,6357518,5308878,2153,7602698,2309,5439882,2825,4277,6427102,5308922,1273,7869694494,1269,1213,6423074,1265,6423054,1257,7865500142,7869694482,1357,1365,5722346034,1177]
def lb68 : Array Nat := #[1361,1345,1005,1341,19604,5439862,4234,7602682,1349,7602674,2341,7471650,5308894,5509646,7602662,1989,1149,6427122,1137,1533,1249,4217,7610894,1581,7853056538,13184,5444050,1737,2337,1105,1837,1101]
def lb69 : Array Nat := #[2189,34568,1201,1877,1401,5660,5444126,11136,1389,6423026,5709562414,1217,1417,7610906,1409,45440,1205,1193,7606742,1173,7610838,18464,7471602,5378586,18496,3957,1985,3969,3985,5448154,5448222,5781127722]
def lb70 : Array Nat := #[5706416690,1953,3101,6562330,7475738,3073,3069,3065,5722210858,3045,3965,3893,3853,3273,3249,3245,3237,3889,6427158,3269,3261,3253,3041,3241,3897,3901,3925,3209,3933,4246,5794497074,4185]
def lb71 : Array Nat := #[2929,1909,2969,2961,1905,2945,2941,5642650158,4461030,5722341934,5374490,2261,2953,5793645102,2169,4037,1885,4041,4045,2861,2841,1913,3973,3033,3981,3037,3017,3013,7857254906,3001,3989,2997]
def lb72 : Array Nat := #[3849,3993,2985,4001,2993,7471594,2973,5378578,5439962,5440026,3573,4462,2133,5513686,5378422,2141,5513746,5448146,6566362,2129,5448210,2145,4474,6566370,3569,7672374,3565,4325870,3553,3525,6562318,3877]
def lb73 : Array Nat := #[3737,3741,3725,3721,5448054,7614946,3869,3881,3765,5706551838,3521,7865631178,5443958,3669,3665,6554114,2165,3661,7606798,3633,3329,3421,2061,4469202,3417,3405,3377,3373,3345,3337,5793448486,3445]
def lb74 : Array Nat := #[3321,3397,2049,5789516326,2017,4177,3297,5646647846,2065,2073,2089,3509,3845,4181,7614934,4446,2085,3861,3592,4438,4025,3473,3873,3469,3457,3441,3465,2053,3453,3449,1413,7853056526]
def lb75 : Array Nat := #[1697,2357,1569,7606750,1681,2397,1677,4133,4237,5378590,2849,1133,4395482,4260318,857,3857,2785,5444062,6562290,7545306,5722411566,9796,7475690,41088,7861436962,2789,4129,1713,25472,1705,1221,613]
def lb76 : Array Nat := #[1701,1597,1625,1621,6357534,1585,4245,2249,2917,1589,1165,2361,4202,5448038,757,1733,1601,7545298,2421,1673,937,1477,853,1933,1649,5710676522,2417,4102,2401,3325,4221,3517]
def lb77 : Array Nat := #[6554126,1397,36992,1809,7406058,4085,4093,1865,5776933414,1817,4174,4089,7537114,2257,1805,4097,5444110,4117,7537102,4121,2293,7869694498,1881,7869628874,1869,4073,2857,2845,2837,2821,4113,2813]
def lb78 : Array Nat := #[2301,2805,2801,2817,2773,2769,7606790,4081,637,4138,633,6357454,4077,34564,693,697,5777981998,5443942,1757,609,753,1485,909,885,2433,1053,1037,2077,2229,1501,2425,2413]
def lb79 : Array Nat := #[2117,889,19712,37760,2473,1785,2201,2449,1089,2445,2105,881,2465,5640356318,2393,2457,2405,2221,35368,17488,2377,873,1085,2369,11852,1065,1061,1057,989,2269,13,1049]
def lb80 : Array Nat := #[7861371346,1069,2944,2321,933,997,1009,1017,2313,7471646,1025,2345,5504311850,17440,1013,993,17424,2185,973,2429,925,5378514,2197,929,4225,11296,4542,2409,7040,2385,2365,949]
def lb81 : Array Nat := #[917,961,5438243378,35340,2381,981,893,1741,1685,1629,1793,1781,4672,1777,1769,5638259250,1749,5444058,1725,2033,7602694,2725,51392,1721,37056,5712777766,1693,1689,1849,4238,4226,5656]
def lb82 : Array Nat := #[1853,1841,1833,33952,4230,11396,1373,2281,5308846,33856,1797,1789,1773,4644274642,1765,1753,1437,1561,1433,1553,1545,35920,565,1541,1525,36880,1449,2093,1557,1549,1537,1529]
def lb83 : Array Nat := #[1505,1489,27008,1497,1081,42880,5438177842,1377,18176,4992,7602718,1665,1653,1633,1661,1281,8191984599590,1641,7602714,1613,969,26896,1405,2157,1429,2005,4458,1445,1605,141,49824,6566382]
def lb84 : Array Nat := #[1253,2037,18556,2025,18080,1969,1189,7852990930,1961,2661,1945,241,35596,1225,2277,6488538,2213,2205,1109,5378522,2193,1645,2181,2173,1917,41092,9232,6566390,22184,1117,6566386,4482]
def lb85 : Array Nat := #[2113,2101,3577,1949,1941,5448114,6784,4636025310,1289,1181,2637,1229,1261,57788,4262,1897,4254,1237,1893,4250,3089,4242,6867255846,4065,1889,2029,2021,1233,2013,49696,2009,2001]
def lb86 : Array Nat := #[5378518,357,35712,49680,11968,1993,41604,1973,18472,1965,3093,3357,2989,3005,6562334,5374430,3025,3053,3061,3077,3085,3817,3109,7861440990,3113,3125,4209,7869768154,5448158,3129,3133,6554122]
def lb87 : Array Nat := #[2909,2753,33344,2865,2873,2893,2901,2877,2885,2889,2905,3145,5647905234,2913,3953,6562338,2933,5437198886,7943029294,5374426,2957,5789516330,3285,3021,3057,3081,3097,3121,3137,3173,3189,3201]
def lb88 : Array Nat := #[3205,3009,6558230,3413,5640561190,3281,3293,5504307750,5504307754,4864,21376,5772755494,3165,6558218,3401,3157,4703191598,7606794,4644413914,6578049574,3141,3153,3161,2749,3169,3177,7861449178,3301,3181,3185,2921,2965]
def lb89 : Array Nat := #[2977,2489,785,801,797,805,813,821,837,841,8196011131430,629,781,2477,2481,2485,2493,2497,2505,2513,2517,2521,5713957414,621,7545330,577,585,589,2613,745,597,1493]
def lb90 : Array Nat := #[3757,617,2529,6357450,3809,665,673,685,6357526,725,733,737,21056,2697,2649,2653,2665,2677,9788,2717,7406054,2685,2689,7406026,2641,2709,2701,2705,2713,5723329038,2721,9792]
def lb91 : Array Nat := #[2741,2733,2745,2597,2533,2541,2545,2565,2561,2569,2581,2585,6724780498,2593,5639373350,2601,2605,19104,2609,2621,2633,2617,2625,2629,6554118,3921,5790302770,4197,4189,3945,3949,5723259430]
def lb92 : Array Nat := #[3977,3997,4013,3917,4017,5793514022,4009,4021,5709759014,5709759018,5505486,4057,4061,5706617390,3825,3789,3733,3769,3777,3785,3797,3801,6492622,4325874,3821,5705568810,4570808798,4901699912242,5437194790,5844801487398,5722411570,7614930]
def lb93 : Array Nat := #[3905,3929,3909,3913,4005,5724443174,5709767206,5709767210,4289,5774840370,4265,4261,4281,3937,3961,4173,4029,4033,4053,4069,4169,4213,4229,4249,4253,4285,4105,5707665958,5642715686,7936737846,4101,5705572902]
def lb94 : Array Nat := #[5505534,5646909994,8191988793898,7861441030,4137,3781,4109,4125,4141,4145,4149,4153,4161,4165,4241,6496722,6144,5642523094,4157,7606758,3529,3513,7541198,3537,3545,5651046902,5440022,4399598,3793,3549,3561,3581]
def lb95 : Array Nat := #[3585,3589,3597,5448150,3605,7606806,3393,7869694422,5705638442,3333,3349,3381,3425,6554094,6554102,3429,3613,3461,3477,5308950,5707669974,3557,7475730,5374486,3489,3497,3657,3677,3681,7932805678,35332,7869628902]
def lb96 : Array Nat := #[5706551826,3701,3709,3641,3653,3673,3697,3705,3713,5706482214,3729,3745,3749,3753,4193,3773,3593,5513682,3617,3217,3409,3433,3481,3485,3501,3505,3541,573,3609,3621,3625,5448026]
def lb97 : Array Nat := #[3637,3645,3649,7865631206,5716054566,1509,1209,301,2225,1317,289,1521,4297,3493,73,2237,829,2373,19008,2509,2441,2577,2525,5713957418,657,153,2453,761,189,1073,721,2469]
def lb98 : Array Nat := #[305,413,701,401,6566422,1305,1093,1821,4178,849,3197,2729,209,205,22400,5448214,1329,7865631202,281,2217,7812,741,49,5704319526,2437,273,45,297,81,1313,277,833]
def lb99 : Array Nat := #[237,4257,1077,9,285,1517,18016,225,65,3685,477,61,201,1813,389,33,265,26192,581,677,229,1461,249,369,57,25984,89,2389,41120,2501,1565,50848]
def lb100 : Array Nat := #[605,3813,957,945,569,557,545,361,533,521,5642453462,509,497,485,461,449,2209,5643567654,825,7941980718,861,51264,4269,4258,1321,26828,901,845,8196011131434,437,809,789]
def lb101 : Array Nat := #[773,749,729,713,689,669,2537,373,257,1709,313,333,593,4466,53,25,2325,2461,2553,4461002,105,5517842,6680,1929,317,765,3717,2681,473,445,25344,2673]
def lb102 : Array Nat := #[601,425,2589,377,4719706674,365,353,41792,349,3601,1957,345,341,329,1801,325,905,7840,321,2233,3353,1717,1285,42688,2573,641,29,541,525,2624,7857254882,705]
def lb103 : Array Nat := #[817,44416,1381,7602722,1169,977,10760,3689,3193,6492626,4461022,517,35872,2693,7406030,529,561,11392,3629,3805,1977,3833,1197,777,17,1309,1141,1245,1277,1761,3389,513]
def lb104 : Array Nat := #[965,457,465,469,1029,489,501,35856,505,1617,2737,3829,537,19616,3117,681,6357510,2757,7406094,549,3761,405,2669,6554146,7865631238,1829,453,717,381,897,39212,397]
def lb105 : Array Nat := #[197,409,417,421,19648,7869698526,3149,433,4391374,441,233,4201,69,261,245,6423070,1153,1045,429,645,1465,221,49856,4293,77,1,253,121,4233,217,85,985]
def lb106 : Array Nat := #[1293,1301,41,293,4273,309,93,1297,553,37,21,793,1021,3105,5,5308930,653,101,1325,269,137,185,157,7610910,161,7610914,165,5780865574,169,173,177,181]
def lb107 : Array Nat := #[4329942,193,2549,385,2557,393,2645,39296,3941,481,2657,5517846,661,213,1121,97,1001,145,337,1421,149,109,865,113,117,7614958,4205,493,125,1473,129,133]
def labelsGet (i : Nat) : Option Nat :=
 (if i<576 then (if i<108 then (if i<52 then (if i<24 then (if i<12 then (if i<4 then lb0[i]? else (if i<8 then lb1[i-4]? else lb2[i-8]?)) else (if i<16 then lb3[i-12]? else (if i<20 then lb4[i-16]? else lb5[i-20]?))) else (if i<36 then (if i<28 then lb6[i-24]? else (if i<32 then lb7[i-28]? else lb8[i-32]?)) else (if i<44 then (if i<40 then lb9[i-36]? else lb10[i-40]?) else (if i<48 then lb11[i-44]? else lb12[i-48]?)))) else (if i<80 then (if i<64 then (if i<56 then lb13[i-52]? else (if i<60 then lb14[i-56]? else lb15[i-60]?)) else (if i<72 then (if i<68 then lb16[i-64]? else lb17[i-68]?) else (if i<76 then lb18[i-72]? else lb19[i-76]?))) else (if i<92 then (if i<84 then lb20[i-80]? else (if i<88 then lb21[i-84]? else lb22[i-88]?)) else (if i<100 then (if i<96 then lb23[i-92]? else lb24[i-96]?) else (if i<104 then lb25[i-100]? else lb26[i-104]?))))) else (if i<256 then (if i<144 then (if i<120 then (if i<112 then lb27[i-108]? else (if i<116 then lb28[i-112]? else lb29[i-116]?)) else (if i<124 then lb30[i-120]? else (if i<128 then lb31[i-124]? else lb32[i-128]?))) else (if i<192 then (if i<160 then lb33[i-144]? else (if i<176 then lb34[i-160]? else lb35[i-176]?)) else (if i<224 then (if i<208 then lb36[i-192]? else lb37[i-208]?) else (if i<240 then lb38[i-224]? else lb39[i-240]?)))) else (if i<368 then (if i<304 then (if i<272 then lb40[i-256]? else (if i<288 then lb41[i-272]? else lb42[i-288]?)) else (if i<336 then (if i<320 then lb43[i-304]? else lb44[i-320]?) else (if i<352 then lb45[i-336]? else lb46[i-352]?))) else (if i<448 then (if i<384 then lb47[i-368]? else (if i<416 then lb48[i-384]? else lb49[i-416]?)) else (if i<512 then (if i<480 then lb50[i-448]? else lb51[i-480]?) else (if i<544 then lb52[i-512]? else lb53[i-544]?)))))) else (if i<1440 then (if i<992 then (if i<768 then (if i<672 then (if i<608 then lb54[i-576]? else (if i<640 then lb55[i-608]? else lb56[i-640]?)) else (if i<704 then lb57[i-672]? else (if i<736 then lb58[i-704]? else lb59[i-736]?))) else (if i<864 then (if i<800 then lb60[i-768]? else (if i<832 then lb61[i-800]? else lb62[i-832]?)) else (if i<928 then (if i<896 then lb63[i-864]? else lb64[i-896]?) else (if i<960 then lb65[i-928]? else lb66[i-960]?)))) else (if i<1216 then (if i<1088 then (if i<1024 then lb67[i-992]? else (if i<1056 then lb68[i-1024]? else lb69[i-1056]?)) else (if i<1152 then (if i<1120 then lb70[i-1088]? else lb71[i-1120]?) else (if i<1184 then lb72[i-1152]? else lb73[i-1184]?))) else (if i<1312 then (if i<1248 then lb74[i-1216]? else (if i<1280 then lb75[i-1248]? else lb76[i-1280]?)) else (if i<1376 then (if i<1344 then lb77[i-1312]? else lb78[i-1344]?) else (if i<1408 then lb79[i-1376]? else lb80[i-1408]?))))) else (if i<1856 then (if i<1632 then (if i<1536 then (if i<1472 then lb81[i-1440]? else (if i<1504 then lb82[i-1472]? else lb83[i-1504]?)) else (if i<1568 then lb84[i-1536]? else (if i<1600 then lb85[i-1568]? else lb86[i-1600]?))) else (if i<1728 then (if i<1664 then lb87[i-1632]? else (if i<1696 then lb88[i-1664]? else lb89[i-1696]?)) else (if i<1792 then (if i<1760 then lb90[i-1728]? else lb91[i-1760]?) else (if i<1824 then lb92[i-1792]? else lb93[i-1824]?)))) else (if i<2080 then (if i<1952 then (if i<1888 then lb94[i-1856]? else (if i<1920 then lb95[i-1888]? else lb96[i-1920]?)) else (if i<2016 then (if i<1984 then lb97[i-1952]? else lb98[i-1984]?) else (if i<2048 then lb99[i-2016]? else lb100[i-2048]?))) else (if i<2176 then (if i<2112 then lb101[i-2080]? else (if i<2144 then lb102[i-2112]? else lb103[i-2144]?)) else (if i<2240 then (if i<2208 then lb104[i-2176]? else lb105[i-2208]?) else (if i<2272 then lb106[i-2240]? else lb107[i-2272]?)))))))
def labelAt (i : Nat) : Nat := (labelsGet i).getD 0
def vb0 : Array View := #[
⟨w 1214,⟨0,by decide⟩,w 1176,q [504,255,420],3,0x408ff4905⟩,
⟨w 1111,⟨2,by decide⟩,w 858,q [676,255,657],3,0x826fe9d3893⟩,
⟨w 1099,⟨0,by decide⟩,w 1172,q [666,202,687],3,0x73bf230046f05⟩,
⟨w 1192,⟨0,by decide⟩,w 1207,q [573,693,240],3,0x9adfd24003cf⟩
]
def vb1 : Array View := #[
⟨w 1241,⟨2,by decide⟩,w 1157,q [643,202,240],3,0x7d0f2325893⟩,
⟨w 1189,⟨0,by decide⟩,w 1049,q [665,437,460],3,0x822f230046f0d⟩,
⟨w 1252,⟨0,by decide⟩,w 1103,q [492,542,556],3,0x787fd3003cf0d⟩,
⟨w 951,⟨0,by decide⟩,w 1195,q [680,404,238],3,0x7b2f43142a7⟩
]
def vb2 : Array View := #[
⟨w 1194,⟨2,by decide⟩,w 1254,q [688,476,238],3,0x3a3fe9a4c002bf⟩,
⟨w 1204,⟨0,by decide⟩,w 950,q [432,483,380],3,0x2087c0cb7a4c002ff⟩,
⟨w 1089,⟨0,by decide⟩,w 931,q [670,429,468],3,0x206bf4c00f3c2a7⟩,
⟨w 1182,⟨0,by decide⟩,w 907,q [531,671,691],3,0x39978198f25833⟩
]
def vb3 : Array View := #[
⟨w 1243,⟨4,by decide⟩,w 1101,q [681,624,180],3,0x3977f44dc0b7⟩,
⟨w 1193,⟨6,by decide⟩,w 1107,q [664,667,180],3,0x1e1bc8c0393c677⟩,
⟨w 935,⟨20,by decide⟩,w 1175,q [538,574,180],3,0xea1e39c05dfc0019f⟩,
⟨w 1258,⟨0,by decide⟩,w 941,q [692,682,170],3,0x3a1f9d86c477⟩
]
def vb4 : Array View := #[
⟨w 831,⟨2,by decide⟩,w 1232,q [554,388,170],3,0xe81e0dc19c011bf⟩,
⟨w 933,⟨16,by decide⟩,w 809,q [660,649,170],3,0x2013c8bbcc0027f⟩,
⟨w 1063,⟨0,by decide⟩,w 996,q [641,654,480],3,0x1c1bc1b805af813⟩,
⟨w 915,⟨0,by decide⟩,w 697,q [596,385,475],3,0x1021e0227c19c002df⟩
]
def vb5 : Array View := #[
⟨w 1179,⟨0,by decide⟩,w 1216,q [511,543,647],3,0xe69e0dc02d7c477⟩,
⟨w 1061,⟨6,by decide⟩,w 973,q [423,477,233],3,0x205bc8c05a7c677⟩,
⟨w 966,⟨10,by decide⟩,w 1249,q [609,419,233],3,0x1d4bf4c068fc00b3f⟩,
⟨w 975,⟨0,by decide⟩,w 1200,q [507,434,174],3,0x40f7818ac167⟩
]
def vb6 : Array View := #[
⟨w 922,⟨4,by decide⟩,w 1184,q [493,529,174],3,0x423fc1b6c6d7⟩,
⟨w 805,⟨8,by decide⟩,w 1178,q [683,433,174],3,0x414fd425c000af⟩,
⟨w 1044,⟨3,by decide⟩,w 904,q [379,482,408],3,0x1e33c8c06b7c003ef⟩,
⟨w 1073,⟨0,by decide⟩,w 1244,q [694,489,205],3,0x109bfd24020cf⟩
]
def vb7 : Array View := #[
⟨w 920,⟨2,by decide⟩,w 1090,q [431,441,205],3,0x427f9192c0209f⟩,
⟨w 970,⟨0,by decide⟩,w 1180,q [668,172,520],3,0x850f8343701⟩,
⟨w 1234,⟨1,by decide⟩,w 1220,q [518,172,640],3,0x409fc180a2f833⟩,
⟨w 801,⟨8,by decide⟩,w 1221,q [390,172,413],3,0x42a7c1801ff8eb⟩
]
def vb8 : Array View := #[
⟨w 1169,⟨0,by decide⟩,w 1196,q [398,402,685],3,0x215bc098fb6c002df⟩,
⟨w 1226,⟨0,by decide⟩,w 1227,q [539,391,563],3,0x215fc095f8017f833⟩,
⟨w 1125,⟨0,by decide⟩,w 1206,q [634,378,418],3,0x20b3e0d0dc167⟩,
⟨w 1167,⟨0,by decide⟩,w 961,q [465,461,648],3,0xaabe049fc25c002ef⟩
]
def vb9 : Array View := #[
⟨w 1097,⟨0,by decide⟩,w 1228,q [414,546,446],3,0x424fd40773c167⟩,
⟨w 1105,⟨0,by decide⟩,w 1106,q [443,607,415],3,0x2133fcd59c327⟩,
⟨w 1096,⟨0,by decide⟩,w 905,q [495,438,580],3,0xe23e45c081bc477⟩,
⟨w 1251,⟨0,by decide⟩,w 995,q [447,449,677],3,0x105de39ca9c01c7f⟩
]
def vb10 : Array View := #[
⟨w 1114,⟨0,by decide⟩,w 1115,q [490,453,454],3,0x20c3c0a6f8024f8eb⟩,
⟨w 1084,⟨0,by decide⟩,w 1074,q [426,427,428],3,0x20cbe0d0dc0141f⟩,
⟨w 1082,⟨0,by decide⟩,w 1083,q [389,615,645],3,0x834f230046f11⟩,
⟨w 1208,⟨0,by decide⟩,w 1078,q [678,406,192],3,0x20d7d0c511⟩
]
def vb11 : Array View := #[
⟨w 976,⟨2,by decide⟩,w 953,q [467,642,192],3,0x41b7e9a4c0d7⟩,
⟨w 968,⟨0,by decide⟩,w 1239,q [577,394,386],3,0x837fd3003cf11⟩,
⟨w 971,⟨0,by decide⟩,w 1174,q [459,662,650],3,0x20b7c044f83386b⟩,
⟨w 911,⟨0,by decide⟩,w 1095,q [532,407,638],3,0x1c53eacd11⟩
]
def vb12 : Array View := #[
⟨w 1145,⟨0,by decide⟩,w 1109,q [466,436,435],3,0x839f0315853⟩,
⟨w 1213,⟨1,by decide⟩,w 1146,q [219,656,455],3,0x3fc79d755863⟩,
⟨w 853,⟨2,by decide⟩,w 1113,q [219,416,684],3,0xe89e06ebc3dc217⟩,
⟨w 926,⟨0,by decide⟩,w 1148,q [393,473,439],3,0x392f8e72a711⟩
]
def vb13 : Array View := #[
⟨w 1170,⟨4,by decide⟩,w 1131,q [383,397,421],3,0x724f836d86b⟩,
⟨w 1139,⟨0,by decide⟩,w 1151,q [528,690,448],3,0x422ff9ab38fb⟩,
⟨w 1153,⟨6,by decide⟩,w 1091,q [411,98,578],3,0x2057c8d9dc0122f⟩,
⟨w 1108,⟨8,by decide⟩,w 957,q [661,98,535],3,0x2037d0d49c0105f⟩
]
def vb14 : Array View := #[
⟨w 761,⟨10,by decide⟩,w 1085,q [564,98,629],3,0x1cfff4c02cfc01dff⟩,
⟨w 903,⟨16,by decide⟩,w 937,q [562,98,663],3,0x1d33eacf5c01a5f⟩,
⟨w 901,⟨20,by decide⟩,w 1060,q [651,98,652],3,0x1005e39c0067c01caf⟩,
⟨w 1257,⟨0,by decide⟩,w 899,q [591,246,496],3,0x738fa8b3853⟩
]
def vb15 : Array View := #[
⟨w 1033,⟨4,by decide⟩,w 898,q [540,246,469],3,0x563fab6b86b⟩,
⟨w 1166,⟨3,by decide⟩,w 1041,q [559,558,253],3,0x201bc8c00fbc01aaf⟩,
⟨w 1199,⟨10,by decide⟩,w 893,q [553,552,253],3,0x1d3be2c096bc01d8f⟩,
⟨w 894,⟨0,by decide⟩,w 891,q [534,551,193],3,0x1025fd24337⟩
]
def vb16 : Array View := #[
⟨w 1000,⟨2,by decide⟩,w 890,q [550,653,193],3,0x3c079192c00d0f⟩,
⟨w 1069,⟨0,by decide⟩,w 887,q [401,639,195],3,0x100bf90401faf⟩,
⟨w 900,⟨1,by decide⟩,w 1185,q [655,513,195],3,0x748fa8cc01fef⟩,
⟨w 1117,⟨6,by decide⟩,w 886,q [625,207,630],3,0x1057e0dc0273c0122f⟩
]
def vb17 : Array View := #[
⟨w 896,⟨20,by decide⟩,w 955,q [481,207,497],3,0x1cc7fcc00e3c01caf⟩,
⟨w 952,⟨0,by decide⟩,w 925,q [509,217,400],3,0x39b7b99938fb⟩,
⟨w 965,⟨0,by decide⟩,w 924,q [503,679,184],3,0x72af4314337⟩,
⟨w 884,⟨2,by decide⟩,w 908,q [544,409,184],3,0x39e7e9a4c00d0f⟩
]
def vb18 : Array View := #[
⟨w 187,⟨32,by decide⟩,w 1030,q [217,506,184],3,0x3817877398cb⟩,
⟨w 1212,⟨0,by decide⟩,w 1057,q [530,250,541],3,0x206fc5380a0f853⟩,
⟨w 918,⟨4,by decide⟩,w 917,q [527,250,488],3,0x1ccfc5380c7f86b⟩,
⟨w 1201,⟨0,by decide⟩,w 888,q [526,549,266],3,0x37ff9d86c667⟩
]
def vb19 : Array View := #[
⟨w 999,⟨16,by decide⟩,w 1076,q [658,512,266],3,0x38c7c5bcc0030f⟩,
⟨w 912,⟨2,by decide⟩,w 863,q [514,175,522],3,0x103be3dd35c217⟩,
⟨w 909,⟨6,by decide⟩,w 967,q [519,175,442],3,0x1e0be0c0143c0122f⟩,
⟨w 932,⟨10,by decide⟩,w 1223,q [517,175,637],3,0xf21e25c0447c01dff⟩
]
def vb20 : Array View := #[
⟨w 1048,⟨0,by decide⟩,w 1047,q [536,286,494],3,0x1eabe8cedc007⟩,
⟨w 1077,⟨0,by decide⟩,w 1046,q [376,445,279],3,0x7a7fab34337⟩,
⟨w 189,⟨32,by decide⟩,w 1242,q [286,545,279],3,0x3d2f997518cb⟩,
⟨w 1043,⟨0,by decide⟩,w 1191,q [555,644,613,462],5,0x783f230046f05011⟩
]
def vb21 : Array View := #[
⟨w 946,⟨0,by decide⟩,w 1149,q [396,672,523,486],5,0x84af230046f0d011⟩,
⟨w 1040,⟨0,by decide⟩,w 1235,q [373,515,610,599],5,0x7a4fd3003cf0d011⟩,
⟨w 1036,⟨0,by decide⟩,w 1035,q [387,606,605,557],5,0x7a3f43142a7011⟩,
⟨w 1034,⟨6,by decide⟩,w 1093,q [622,604,187,603],5,0x7a0f2300e4f19dc00122f⟩
]
def vb22 : Array View := #[
⟨w 828,⟨20,by decide⟩,w 748,q [508,505,187,444],5,0x3cf78e70177f00067c001caf⟩,
⟨w 928,⟨0,by decide⟩,w 1086,q [608,452,485,212],5,0xb33fd24140337⟩,
⟨w 1027,⟨2,by decide⟩,w 1248,q [600,450,673,212],5,0x1d7fc8c9624c000d0f⟩,
⟨w 1183,⟨6,by decide⟩,w 1029,q [377,381,189,547],5,0x79df230169f19dc00122f⟩
]
def vb23 : Array View := #[
⟨w 892,⟨10,by decide⟩,w 945,q [628,451,189,614],5,0x74ffd301a3f002cfc001dff⟩,
⟨w 954,⟨0,by decide⟩,w 1116,q [631,627,287,616],5,0x1dffc0c560b38053⟩,
⟨w 1070,⟨4,by decide⟩,w 775,q [620,498,287,464],5,0x1e6fe0db636b806b⟩,
⟨w 1072,⟨16,by decide⟩,w 927,q [303,247,215,619],4,0xe8df5650e3cc03d7⟩
]
def vb24 : Array View := #[
⟨w 944,⟨4,by decide⟩,w 1067,q [301,230,196,272],4,0x38dff50636c00b7⟩,
⟨w 936,⟨8,by decide⟩,w 1071,q [277,220,213,272],4,0x719f432d7025c0527⟩,
⟨w 1056,⟨2,by decide⟩,w 969,q [221,210,258,256],4,0xf33e464b03dc0157⟩,
⟨w 1205,⟨2,by decide⟩,w 1219,q [267,305,646,296],4,0xeebe464b13dc0017⟩
]
def vb25 : Array View := #[
⟨w 1164,⟨1,by decide⟩,w 732,q [216,294,611,223],4,0x3b3f81ba000178033⟩,
⟨w 1037,⟨1,by decide⟩,w 1045,q [201,285,290,275],4,0x1d9be0c75c558033⟩,
⟨w 913,⟨4,by decide⟩,w 1058,q [203,243,229,293],4,0x794feb205b806b⟩,
⟨w 1050,⟨2,by decide⟩,w 1210,q [298,297,241,463],4,0xecbe464b005c00d7⟩
]
def vb26 : Array View := #[
⟨w 837,⟨2,by decide⟩,w 930,q [231,211,222,208],4,0xec9e464b055c0217⟩,
⟨w 1014,⟨1,by decide⟩,w 1001,q [280,276,300,281],4,0x763faba0cc00017f⟩,
⟨w 934,⟨8,by decide⟩,w 1068,q [299,239,232,281],4,0x761f14e26e3ac0757⟩,
⟨w 1062,⟨1,by decide⟩,w 997,q [228,218,235,248],4,0x3b07d4c5c198063⟩
]
def vb27 : Array View := #[
⟨w 1092,⟨4,by decide⟩,w 1224,q [265,259,234,251],4,0x1d7bf226e173806b⟩,
⟨w 1066,⟨4,by decide⟩,w 998,q [214,479,236,204],4,0x75df14e019be3db806b⟩,
⟨w 960,⟨2,by decide⟩,w 994,q [284,263,225,636],4,0x3ae7837067005c0367⟩,
⟨w 1143,⟨2,by decide⟩,w 1156,q [295,289,302,257],4,0x3a57837067055c0217⟩
]
def vb28 : Array View := #[
⟨w 1160,⟨16,by decide⟩,w 921,q [264,269,302,224],4,0xf09ef6f31f9c001a5f⟩,
⟨w 1161,⟨8,by decide⟩,w 1162,q [274,282,375,283],4,0xeb1f9097181c00105f⟩,
⟨w 717,⟨0,by decide⟩,w 776,q [30,26,31,32,19],7,0xe43e063b03600ac000167⟩,
⟨w 895,⟨0,by decide⟩,w 1165,q [29,27,25,20,28],7,0x38f7a1a0c1402a700001⟩
]
def vb29 : Array View := #[
⟨w 1120,⟨4,by decide⟩,w 1198,q [40,24,33,46,50],7,0x1ca3fac826e005b80006b⟩,
⟨w 1123,⟨2,by decide⟩,w 1124,q [36,48,38,22,56],7,0x756f23258930005c0000d7⟩,
⟨w 1128,⟨2,by decide⟩,w 948,q [49,21,37,43,35],7,0x3d379192c0f70055c000217⟩,
⟨w 1129,⟨1,by decide⟩,w 723,q [51,41,39,23,34],7,0xab3f063ae2ac019800063⟩
]
def vb30 : Array View := #[
⟨w 1126,⟨0,by decide⟩,w 1025,q [53,62,55,45,42],7,0xe0fe067305600b3800053⟩,
⟨w 1132,⟨0,by decide⟩,w 1134,q [47,52,54,60,44],7,0xe61fd2414034000337⟩,
⟨w 897,⟨0,by decide⟩,w 1138,q [119,120,128,139,118],6,0x1c5ffa03090050000d⟩,
⟨w 798,⟨0,by decide⟩,w 1142,q [135,114,109,142,115],6,0x3aaff590900500001⟩
]
def vb31 : Array View := #[
⟨w 741,⟨0,by decide⟩,w 738,q [149,158,153,156,160],6,0x1c3bfa030900d00001⟩,
⟨w 780,⟨0,by decide⟩,w 777,q [278,191,332,209,206],6,0x1dfbfa9b0900500011⟩,
⟨w 768,⟨0,by decide⟩,w 765,q [288,344,261,292,291],6,0x20ebfa030900d00011⟩,
⟨w 1154,⟨0,by decide⟩,w 722,q [384,183,474,472,470],6,0xf15e86030500d00011⟩
]
def vb32 : Array View := #[
⟨w 1098,⟨0,by decide⟩,w 977,q [424,171,399,560,425],6,0x41e7f490500d00011⟩,
⟨w 850,⟨0,by decide⟩,w 845,q [127,105,106,121,103],6,0x1e6bc0c7606c015800053⟩,
⟨w 841,⟨0,by decide⟩,w 750,q [162,157,154,163,152],6,0x30a7f590900100011⟩,
⟨w 839,⟨0,by decide⟩,w 838,q [141,110,144,46,107],6,0x20fbd0d90500100011⟩
]
def vb33 : Array View := #[
⟨w 784,⟨0,by decide⟩,w 764,q [237,304,244,268,56],6,0x210bfa482801300011⟩,
⟨w 823,⟨0,by decide⟩,w 873,q [151,148,159,150,164],6,0x793fc8ec0d800800053⟩,
⟨w 867,⟨0,by decide⟩,w 861,q [336,262,260,226,245],6,0xf8bf56030d00100011⟩,
⟨w 799,⟨0,by decide⟩,w 797,q [116,100,132,43,134],6,0x1437fa486801300011⟩
]
def vb34 : Array View := #[
⟨w 793,⟨0,by decide⟩,w 791,q [117,41,147,111,146],6,0x3f4f819ec15800800053⟩,
⟨w 783,⟨0,by decide⟩,w 829,q [18,16,5,13,4,14],9,0x1f03fa030900d00001000000011⟩,
⟨w 1187,⟨0,by decide⟩,w 1059,q [11,6,15,12,7,17],9,0x3e57f590900500001000000011⟩,
⟨w 822,⟨0,by decide⟩,w 939,q [61,73,71,76,78,75],8,0x1e4bfa482806800013000000011⟩
]
def vb35 : Array View := #[
⟨w 812,⟨0,by decide⟩,w 880,q [66,74,77,70,79,68],8,0xf97e86030500d00001000000011⟩,
⟨w 854,⟨0,by decide⟩,w 847,q [97,122,131,186,123,108],8,0x1f37fa03090050000d000000001⟩,
⟨w 814,⟨0,by decide⟩,w 958,q [10,3,0,1,2,9,8],11,0x1c13fa03090050000d00000000100000000000000011⟩
]
def viewsGet (i : Nat) : Option View :=
 (if i<72 then (if i<36 then (if i<16 then (if i<8 then (if i<4 then vb0[i]? else vb1[i-4]?) else (if i<12 then vb2[i-8]? else vb3[i-12]?)) else (if i<24 then (if i<20 then vb4[i-16]? else vb5[i-20]?) else (if i<28 then vb6[i-24]? else (if i<32 then vb7[i-28]? else vb8[i-32]?)))) else (if i<52 then (if i<44 then (if i<40 then vb9[i-36]? else vb10[i-40]?) else (if i<48 then vb11[i-44]? else vb12[i-48]?)) else (if i<60 then (if i<56 then vb13[i-52]? else vb14[i-56]?) else (if i<64 then vb15[i-60]? else (if i<68 then vb16[i-64]? else vb17[i-68]?))))) else (if i<108 then (if i<88 then (if i<80 then (if i<76 then vb18[i-72]? else vb19[i-76]?) else (if i<84 then vb20[i-80]? else vb21[i-84]?)) else (if i<96 then (if i<92 then vb22[i-88]? else vb23[i-92]?) else (if i<100 then vb24[i-96]? else (if i<104 then vb25[i-100]? else vb26[i-104]?)))) else (if i<124 then (if i<116 then (if i<112 then vb27[i-108]? else vb28[i-112]?) else (if i<120 then vb29[i-116]? else vb30[i-120]?)) else (if i<132 then (if i<128 then vb31[i-124]? else vb32[i-128]?) else (if i<136 then vb33[i-132]? else (if i<140 then vb34[i-136]? else vb35[i-140]?))))))
def nb0 : Array Node := #[
n 0 3 [504,255,420] 0x486ceca3b0da45e8a86364317a1b4327a76e92863b,
n 1 3 [676,255,657] 0x74e1bd6f26d6e1b74e93ea4f4c6da693e86f4ce9fbaddd3a7d36b7,
n 2 3 [666,202,687] 0x8de0ce0227ca0113e0ce011bc523150c3390c523067430046f230113e230046f430089f,
n 3 3 [573,693,240] 0x4805af8370079e06e016be9003cfe801e7e980b5f69801e7f402d7f4c9e837749d3037,
n 4 3 [643,202,240] 0x4b06706f2606e0ce96932349e986769a4c8c19f4c96460dc464bd3037,
n 5 3 [665,437,460] 0x8dedb0263ed0131f6d8046f348cdabdb559a46dbab0046f230263e230046fab0131f,
n 6 3 [492,542,556] 0x79e12e049fda024fe12e00f3cdd336ac4baacdd3097ab003cfd3024fed3003cfab0127f,
n 7 3 [680,404,238] 0x2ab3f9aa779ab394a9d0ca9c73d670e72a7435671ce2a1f990c51cef3,
n 8 3 [688,476,238] 0x9300abff30057ef300abf93002bfd3002bf1ce02afc39c00aff4c02afc73a4f4fcda6931cef3,
n 9 3 [432,483,380] 0x93567f3005fef356793002ff032de005fe04afeb38095f8017f8196f5670257e93032dfe6032de930257ef3,
n 10 3 [670,429,468] 0x79e0093e0537d5380a6f8024f803cf2a7d32a71ce0127c39ca9f4c0127c73801e7e9814df69801e78e7014df,
n 11 3 [531,671,691] 0x4b09bd999ec2696330331e3302e9e2602e9e330331e1302e9e4b0331ef60331e4b02e9e7b,
n 12 3 [681,624,180] 0x26ec2ee62dce6c2e4dc2dfa16e1df0b83b85bf70bba730ee4dc1dce7d137,
n 13 3 [664,667,180] 0x6e0139ee79dce60139e0dd9dc8d9dc3b809cf077677230139e233987706e0ee732300e4f,
n 14 3 [538,574,180] 0x79801c7b98019f39801c7f9800cf8e70019f0ee00e3c1dc0067c738038f0e739877f3077398e70177f,
n 15 3 [692,682,170] 0x1b327738ee733271b4773b47722ec9c45d1dcecc9c8b86cedcc761b22e73
]
def nb1 : Array Node := #[
n 16 3 [554,388,170] 0xce0225ee6046fce60225e19c046fc1b808df9170225e22e0237e0dc044bc8b8338377303706722e73,
n 17 3 [660,649,170] 0xf3000df73004fe73000dff30027f50e004fe45c006f88b8013fa87000df22ef350ee650ef322e73,
n 18 3 [641,654,480] 0x16beeb02e1e2602e1eeb016be1306e137beb3d84c1bbadec02d7c1b8170f03700b5f7b0170f,
n 19 3 [596,385,475] 0xce64ee600b7ce664e19c00b7c044f8016f816bf64e02d7e005be0227cc9c0b5f8338089f730089f06702d7e73,
n 20 3 [511,543,647] 0x16be005de0617e3b80c2f8017780b5f47706e8ee45c017788ba3b837002ef22e016be0dc0c2f81b805af9170185f,
n 21 3 [423,477,233] 0x4180287d1e775180287c1b3b91b3b99700a1e32ecee460143c46a332f0632ea3230169f,
n 22 3 [609,419,233] 0x12e0223f4602cfd460223e25c02cff4c02cfccb8111f19700b3fd30223ed35199712e32ea3d301a3f,
n 23 3 [507,434,174] 0x2b3b7a32cea33b72b16703167abb75459c0cedea2b03a3018aeaa3,
n 24 3 [493,529,174] 0xdb0163fa3daea30163fdb6d7836d7a8163f55b5e0c058feadb83a341b6eaa3,
n 25 3 [683,433,174] 0x12e00e5f46002bd4600e5e25c002bd6b80057d40397aa0015eb5c01cbea12eb5e8cb5c25eaa3,
n 26 3 [379,482,408] 0xd6fb0c1077d4083bd8606b7c00fbc8d8631ea18ec323a88c06b7c63820ef0c701adf23020ef,
n 27 3 [694,489,205] 0x4812078c70419e18e0481e9020cfe810679970481e32e0419fd0240f32e4f463ba49970c7,
n 28 3 [431,441,205] 0x4b01a0f18e0827c31c0683d2c0827c8c0827ccb81a0f1970209f2301a0f32e4b2318e23259970c7,
n 29 3 [668,172,520] 0x86ec3e6e173761c37060c1ce1b20c1b0f286f07cdd0686f9737,
n 30 3 [518,172,640] 0x28bec302bbe6602bbec3028be338319d70d519c1b0ea028bf060577d06028bf5015df,
n 31 3 [390,172,413] 0x7fec3039bfd6039bec3007feeb83758a7c30a775c1b0c53801ffc181cdf41801ff8a701cdf
]
def nb2 : Array Node := #[
n 32 3 [398,402,685] 0xdb3b7a3005bea33b7db002df0263e005be05afddb80b5f8016f8131f3b702d7edb0263f460263edb02d7ea3,
n 33 3 [539,391,563] 0x5fec3e6e66e6ec3005fe330257e3302e9f8602e9e330257ec302e9e005fe04aff9b8095f8017f8174f737,
n 34 3 [634,378,418] 0x86e009de0137cb38026f80277c3716783167a804ef5459e0c013bea86f060137d0686f5004df,
n 35 3 [465,461,648] 0x12e76f4600bbd4676e25c00bbc093f801778185f76e030be005de049fcedc0c2f84b8127fa30127f097030bea3,
n 36 3 [414,546,446] 0x3b9e0083e05bfcb380b7f8020f81dcf1675ae2cf50083ea8b3ad70041fa80ee7ad702dfe5ae03b9f5016ff,
n 37 3 [443,607,415] 0xace009de0137d938026f80277d67327f332773009de73327f3004ef73567f3009bef356773004df,
n 38 3 [495,438,580] 0x40de0083e05bfe3b80b7f8020f8206f47750e8ee45c020f88ba3ba870041f22e040dea1c0b7f94381037917016ff,
n 39 3 [447,449,677] 0x54e02ede023bc0e3f8047780bb7aa701c7f1ce038fe1dc0bb783b80e3f8e70176f0ee54e39c0477873953877008ef,
n 40 3 [490,453,454] 0x93ec3e6fd6e6ec30093eeb029beeb02e1f8602e1eeb029bec302e1e0093e0537f9b80a6f8024f8170f737,
n 41 3 [426,427,428] 0x86e02ede023bc0a0f8047780bb7c370141f830141f14e05dbc29c0507e0c05dbc53a1bc1808ef41a1b8a7008ef,
n 42 3 [389,615,645] 0x8de6b02d1f10168f358046f448d1636b31a2466b630046f2302d1e230046f630168f,
n 43 3 [678,406,192] 0x2beece2b37d95143458fecc68a1bed8c543b3218ac6b3,
n 44 3 [467,642,192] 0x93367b31aeb3367930d7d30d7636ce630d7d33676349e9d9b4d26c6b3,
n 45 3 [577,394,386] 0x79ed8e08cbe20465ed8e00f3d1d3458f6398d1d36c763003cfd30465ed3003cf630232f,
n 46 3 [459,662,650] 0xcefbb36b59bec339ac044f9ac0b47fd80b479ac044fbec0b478338089fb30089f06702d1eb3,
n 47 3 [532,407,638] 0x6803ddc57600ed46ad16300e6346ac01d8cdabbb559ac6bb
]
def nb3 : Array Node := #[
n 48 3 [466,436,435] 0x2b007bb535d8039594c0ca73601d3653030079b1581dd80c5736bb,
n 49 3 [219,656,455] 0xab1c74eec64ee38f56633ae38f19d8d19c71ceb98e3393b9d7ab1d72778ceab,
n 50 3 [219,416,684] 0x1ee38e9dd0b93b8e38f72170375e38e066fd0b80cdf8e381baf2170337e4ee06ebc7b80dd793b819bf0f7,
n 51 3 [393,473,439] 0x54e38e05c7e202e3e38ea9d11ce8b19c731a239c71d8ca9c738171f0e72a7630171f,
n 52 3 [383,397,421] 0xdb1c74eed64ee38fb66b833585738e0ae6b831c70aedb834ee836d857277,
n 53 3 [528,690,448] 0xace38e05c7fec05c7c71eb3befcdf76671d66fbf31c7b3567f302e3ef3567b30171f,
n 54 3 [411,98,578] 0x6776580bff6b00bff65e770122f23658476b0476591b588d9dc2380bff0476772300bff,
n 55 3 [661,98,535] 0x527658143fb30143f65d270105f4365847b304765a1d990d49c238143f047527430143f,
n 56 3 [564,98,629] 0x167ecb0285fb1c050bd9602cfc077ff4d9611f63823b2f4f63b4c02cfc238142f04700b3fd30142f,
n 57 3 [562,98,663] 0x3d7658159fbb0159f65bd701a5fab65847bb04765d5ddaacf5c238159f0473d7ab0159f,
n 58 3 [651,98,652] 0x33ecb02b9e71c0573d960067c072bc73b2c239c7047658e738e1ce0033e11c0ae7823800cf8e7015cf,
n 59 3 [591,246,496] 0x2cecbb6ea6b6ecb2ce53a94e6f2d3653ab2e6c59eb6dd51679b5b7,
n 60 3 [540,246,469] 0xdaecb0483ed60483ecbdae6ba9ac2be582b9aeacb0aedaf50483eab6b8570241f,
n 61 3 [559,558,253] 0x2a02f3fc606abdc602f3f501aaf2301aaf8b02f3e8b01aaf2302f3e2371c5d516e323003ef,
n 62 3 [553,552,253] 0x7580c07f181d8f7180c07f580ec783701d8f8b0301e8b01d8f06e0603c0393dc717d68b71837025af,
n 63 3 [534,551,193] 0x4b33c5b3745b33a4cdfa66e11f3382399bf599c2393d8b74908e8b
]
def nb4 : Array Node := #[
n 64 3 [550,653,193] 0x4b017ff8b01a1e8b017ff4b00d0f2300d0f08e05ffc11c0343c8c05ffc2392c8e2c464b08e8b,
n 65 3 [401,639,195] 0x8132ff181faf718132f8407ebf203f5e15c132f82b80fd7e40997c2b839e36410aee3,
n 66 3 [655,513,195] 0x3301c6fe303fdee301c6f3301fefa80ff7857038de0ae03fdf501c6f0ae33af1aa330aee3,
n 67 3 [625,207,630] 0x9cf267017fed6017fe4ce0273c048bc1b933a076b20726706ed601c9e0139e81c05ff903804e783700bff,
n 68 3 [481,207,497] 0x38f26702b9e71c0573c99c01c780e57f9933a0738e40e4cfe671c05dfc00e3d03815cf2070038ff3015cf,
n 69 3 [509,217,400] 0x64ecbb6ff6b6ecb64efb737dd9e5acdf6e6cbb332773b6e73327b35b7,
n 70 3 [503,679,184] 0x28002fa0766e40e000be53374333708e0017c11ccdd0c0017c238a8681c862847207,
n 71 3 [544,409,184] 0x9301e8f40e0343c81c07a3e4c0343f4c0343c2381e8f04700d0fd301e8f08e93d340ed349847207,
n 72 3 [217,506,184] 0x7326740f9640e4cee6cb0eecb08e99c11d961dc99c239cc3ba0707739847207,
n 73 3 [530,250,541] 0x283e4ce0887d4c0887c99c0a0f94c5394e6d33a6ca629c99e6c0507c538221f0a70141f9b0221f,
n 74 3 [527,250,488] 0x31fe4ce0967dac0967c99c0c7f9ac539ac2ba67057358a72670ae031fe29c12cf85380c7f8570259f,
n 75 3 [526,549,266] 0x1b0005f40f99c81c0017c6d99ced99e2c002fa2d99cec0017e2c367681c761b8b207,
n 76 3 [658,512,266] 0xf3006af40e00c3c81c01abfcc00c3d4380187c5806af4580187a87006af8b79a8740e50ef38b207,
n 77 3 [514,175,522] 0x9ae52fc9d0bb9394bcd72171ee52e61d0b8c394b8f742e1ee9ae61f938c3a6b8f7727,
n 78 3 [519,175,442] 0x28794b80bff6b00bff29700a1e0245f0652e61dac61ca5e0dac05a7c0143cc380bff1870050f8300bff,
n 79 3 [517,175,637] 0x223e52e050bf6380a1794b8111f01dff12e52e61f638c394b897d8e0347e0223e61c0a178c38088f8970142f
]
def nb5 : Array Node := #[
n 80 3 [536,286,494] 0x76ecbb6e01d6dd96edc01e8c01eef2d7600f46cbbb3b7a3b6ea33b7bb5b7,
n 81 3 [376,445,279] 0x6809a798766e30e0269ed337ab33708e04d3c11ccdeac04d3c239b5661d566847187,
n 82 3 [286,545,279] 0xa329730f9630e52f46cb32ecb08ea5c11d9665ca5c23a8ccb98719751847187,
n 83 5 [555,644,613,462] 0x967a20259efb00012cf4404b3cd6009678000978a0025e0ce000978009679ac04b3d1004b3c0004bc19c004bc50004bc041c0227c41c011bc107,
n 84 5 [396,672,523,486] 0xff44003fc01c00003fd1000ff358001fe00025e680097b6c0012f0000ff358007fa20007f800097b6c004bcd0004bc165c04c7d65c011bc597,
n 85 5 [373,515,610,599] 0x3af4400ebc01c0000ebd1003af6c7000ebc0073bcd01cef0970073bc000ebdb1c00ebd1000ebc0073bc25c073bcd0073bc165c049fd65c00f3c597,
n 86 5 [387,606,605,557] 0x56e895b8e38015ba256efb0adc041ca9c41d59c10702b77d95ba215b8083ab3883953820e00525ef30292f140292f,
n 87 5 [622,604,187,603] 0x44fe0245e044fecb00089fc001afa072670006be0dc0273c001afb9804e78006be06a3c8d96006a3c23b2c00d4791b3b801a8f0eecee00d478001af80727801af9cc0035f,
n 88 5 [508,505,187,444] 0xd4f01caf00d4f658001a9e00687d03933801a1ff30038f00343ee60071e00d0f8202f1cecb00405e11d960080bc73800cf80202f0ee0033e01017800d0f80bbf80d0f9cc01a1f,
n 89 5 [608,452,485,212] 0x1399b8138002f8001399b813b33804e084e2a1386c4270027667027337009c109c3684e2884e0c8e3b64724647,
n 90 5 [600,450,673,212] 0xb00d0f0580f478002c0343c1602ffe02c001dfd2600efe0ce003bf802c05ffc1601a1e02c001dfc19c01dfd26003bf80124f81b8124f92c0249f,
n 91 5 [377,381,189,547] 0x427c048bc0427d9600084f80035f30e52e000d7e0c0143c001afd1802878006be0797c8d9600797c23b2c00f2f91b3b801e5f32ecee00f2f8001af80b4f801afa8c0035f,
n 92 5 [628,451,189,614] 0x4ffe03bfe04ffecb0009ffc00cf79872970033de25c0447c00cf7d18088f8033de07aff4d96007afc23b2c00f5fe98059f801ebf32e0167e00f5f800cf780d1f80cf7a8c019ef,
n 93 5 [631,627,287,616] 0x8729843b2c0021ca610e00e04380f38b38f39db83ce010e00e10e53021c079cedc79c59c1e7041751a0b8ac417,
n 94 5 [620,498,287,464] 0x133cd60099ecb00004cf35802678e380099e05b6d72d80b1f85b0004cf1c7004cf3580099e05b0163f2db6b85b0007cf51803e7b6c007cf,
n 95 3 [303,247,215,807] 0x3cdedc0067deca1deeac0113d560089eab0e7ab
]
def nb6 : Array Node := #[
n 95 3 [824,303,247,215] 0x1eca1deeac0113d561cf567309800cffe7ab01f9f,
n 95 4 [303,247,215,619] 0x1e620effcdcdeb9cc3fa7b9f99eba877e77b7ae7b7e750e7aef6f350ee650ef37b39d59eb877fce0ee7af57f9d56730efe60089e73abf35588b8e77b0e7117ab287,
n 96 3 [301,230,196,825] 0x36d75d9dea83af439dd0e77447d,
n 96 3 [198,301,230,196] 0xaa0f3d0e77447da30b7836775cfd0110f,
n 96 4 [301,230,196,272] 0x36c3fbfedd18b751883dfa3db0b7832e7c8b764b9e0c2df2db83a341b6f2a3e85b9975ce32e16fd5ceea8c73ed873a8fbb6eaa47062357a83,
n 97 3 [277,220,213,832] 0x12ebae0167f52d7aa18022790c0113c86d343,
n 97 3 [198,277,220,213] 0x2a5af9430044f21b4d0d4608059fe0743019af,
n 97 4 [277,220,213,272] 0x25c3fcf897a3a4ea30fdbf4625d49d6bb03e693b2c0eb5d49f212eb5e8cb5c25f2a34352732f81c65d49d0f0390d4665c4b80227a8d0c4b90d5d3cb4d5432d7,
n 98 3 [221,210,258,972] 0x1ee78e3ddedc0143d2c7ba0388e8c7bd18f701d2f317,
n 98 3 [537,221,210,258] 0x963dd01c8c7b80017a588decab8f7018ef7b77b4b0029f,
n 98 4 [221,210,258,256] 0x3dd35e8caba8d35c7b8aba58abbdcd73d8aba5cd725b6c638f70c76da587b9187fbf2332e55c65c3fd7997232ae233c732e3dc65cf1c8c3dccb92c8dec464b32e7b,
n 99 3 [267,305,696,296] 0x30c0b819d7e1817c302e4b2302e9ce0477e041df5623ab,
n 99 3 [782,267,305,296] 0x9605c132fc8c0ba73a588eae7b817033af07fcfab23ab23,
n 99 4 [267,305,646,296] 0x13dd8603a3c0b80747b0e7b80ba5a838c702e18ea0e9605c961fffd2c63cf70c71015e31d2d3dc8c6665c0b8cb8cc8c0b88d3deac0747aad3dc8c03a3eac964631c464bab0c7,
n 100 3 [216,294,223,819] 0x33e863ba22fd0f701adf035407d3a7,
n 100 3 [1127,216,294,223] 0x3a6616e06a80fa74f860005fd07b5f0f701adf
]
def nb7 : Array Node := #[
n 100 4 [216,294,611,223] 0x17b0c3caf8cc400fb0c00178cfac322e6622ec3e99ba01b9e31c0017863806e7f4000bc0c675c3546606c3a800178180dcf0180017d40373c0c9707d4192c0dd,
n 101 3 [201,1237,290,275] 0x2ac4cf5c08a3c4cebedd58073f810979989eda0ead5,
n 101 3 [458,201,290,275] 0x156a319aa26014fe0131e75cc5cebb17ab00e7f7d7,
n 101 4 [201,285,290,275] 0x55b0e8ccd46c3ab199d709b1733317099d719b176d9d7ab1d76db1755c18cea26a8ce0c2753c783ab419e3d6ad50fb3f5833ae830fe5f0751d7,
n 102 3 [203,243,293,1087] 0x6b5d7677ce581887f411dd2377447d,
n 102 3 [198,203,243,293] 0x6415f3d2377447d0048f5d76775cfd0110f,
n 102 4 [203,243,229,293] 0x5bb2c3edf9ac3ed7b2c5b9af26b0af960ae6bcb2c2b973e45bb25ce15c2dfacb08ed646ecbeb5ba16e11d7382385bf573baa91e446af59,
n 103 3 [298,297,241,271] 0x2ea0e05c97c68b02e015be02f3e4605cccc62363,
n 103 3 [959,298,297,241] 0x9605cb9c8c0ba73a588d8c6b81700daf008ff63236323,
n 103 4 [298,297,241,463] 0x2eecfc635dc6ece05c35d2c420fa5c58d7458742f8b4b1ae4b5078b02e8b5074b017230d763ece630d723ece231984702e08e332302e632591c588c96c68b,
n 104 3 [231,211,806,208] 0x2ae85c03a7d2d0bba3bdb805ffe5a17cb42e2301d2f317,
n 104 3 [227,231,211,208] 0x9685dd1c8d0b80be7a588decaba1700e9f7b77b4b015ff,
n 104 4 [231,211,222,208] 0x15765f2742ee4ecb2ae42e966b8b42e8b35a5a17258abbdf273d8aba5b93918fb84742e08e3ee4685c46214fc8c239570470fbbe11c8c55c2392c8dec464b08e7b,
n 105 3 [280,276,300,1144] 0x33e88bba22fd21701aaf9b5537d3a7,
n 105 3 [597,280,276,300] 0x74cc5b8cd54df4e9f8c005ffa0387e42f375,
n 105 4 [280,276,300,281] 0xcc3f0799f18017f7187defe3330017fe80167c58017f4580167f400bfbae322e6622ee3e8cea002ff3600b3d36002ff5002cf9b19d78d519cdb8ea4b0afd05725d5d
]
def nb8 : Array Node := #[
n 106 3 [299,239,232,862] 0x3ac9b8029789b8029793721701d8f9b0a74d9376b7,
n 106 3 [597,299,239,232] 0x4dfad85e6c29d364ddadf8dd5c9b80a4f90bcd8a7,
n 106 4 [299,239,232,281] 0x1d61f0ffaf8fabb8c3ebff1f5bab9370036f8beae8b0036f26fd5c4ddc717d600a5ee326eeb14eeaf3600dbd36eae29c00dbe6dd629f8c29dd736e314e06e15c9b82b81b8a7137,
n 107 3 [228,1130,235,248] 0x4d8f2cd6c602afe0451e2719dad8dad8c084bc55d5,
n 107 3 [674,228,235,248] 0x4d8cb1eac601c7e66a89b17630157f133173300d3f,
n 107 4 [228,218,235,248] 0x3365f1b1b8d96666362e6b8cec68ce6b62e638ce1362e6662e138ce33a8fb857630571f7a98c2b8cea26a8cc2b84ea1f1fea15d8b82b87b4f0af5317,
n 108 3 [265,259,251,866] 0x6b26e40e26ec4e4dc05c0273f20aec9375e7,
n 108 3 [430,265,259,251] 0x1376b0036fc82bb24dd79d339739370140f017009cf,
n 108 4 [265,259,234,251] 0x17393387b3f3587e4f2675ce6b26e4ce81dad89c99c9bb589bb0ba075ce40ec2e4dcb9f26b0ae99c15cd792670ae5cf9c2ec973857617c8338a726e14e0cf9137,
n 109 3 [214,869,236,204] 0x9b5800278082fb580cdfeb13038df07c4f6bfbeb13eb13057,
n 109 3 [871,214,236,204] 0x26e33582bfd81ae782d07d980077b5800ef13038df07e5f,
n 109 4 [214,479,236,204] 0x9933f1b5b8c99c4cd60337df6003bdac003bdf60337cd6003bdd60337c4c0337dd6003bdedc539ac2bfd82b9ac53bec2ba838a7130a75070ae260ae2083c2b8a7001de14e1fafc5385700cdf,
n 110 3 [284,263,225,254] 0x2ea0e05c0417c0603c33817607037e34581701f7f000ef,
n 110 3 [1209,284,263,225] 0xce05d81c1b8172e70ce06f66d9c0b806d78082fd9867008ff,
n 110 4 [284,263,225,636] 0x17767e36cee376702e6ce19cd9ecfb3accd9c33f6706775a0702e40eeb0ce02e0dc29778378b6ce8b0f91f160ddb381ba83c581745a838370178b06706f6606e0cf16b3,
n 111 3 [295,289,1245,257] 0xaba1700e9f4ce40e85c19c1ba177477b700bff7b0377b
]
def nb9 : Array Node := #[
n 111 3 [227,295,289,257] 0x33a17051bf06e85dacf606ef655d0b8074f80a17bdbbd837,
n 111 4 [295,289,302,257] 0x2ae4cfc9d0bb939339572170ced8e81d0b903b6386742e0ce1847c33a072ae40e1bcfd0386715706e6b8b42e8b3583742e06e2aef7c9cf62ae0ddc9dec19c1ba070370677b207,
n 112 3 [264,269,929,224] 0x267bb044ff4ce40f76f37b8b00f3f7b7015cf7b2877b,
n 112 3 [227,264,269,224] 0xf3bb0754f7b459eca1deff3dd8227f81c3fbdbbda87,
n 112 4 [264,269,302,224] 0xfce4ce0567eec0567c99ff380d2ff980737a07bb20700e6ff3bb798613ff340ff9c81c3097a07f37e77b1c78bbb458e3bddd943bf3bd8159f3dbf3a870159f7b79a8740e50ef37b207,
n 113 3 [274,282,964,283] 0xa5ecc11ebd4b8c3d984be6ccd9c05c050bf25af9,
n 113 3 [878,274,282,283] 0x25ecc1443f366d9d92d7ce07b3047af0387f017cad7,
n 113 4 [274,282,375,283] 0x181ca5c0a1fd980a1f94be070105f12e01cde61ecc61c039bc4bd984b8798f12e61f038c38616f30e25d81f2d8e0027ecc0027db1f3665aec0f90287ecb03ad70143fc84bad730e5ae12f9187,
n 114 5 [26,337,31,32,19,321] 0x64e8315af72b51958d83386ce61b2b1b701c18872cf50112f2ba32b55cc6eb060ddadc1b967dae06e5680e3606ee63b,
n 114 5 [30,337,31,32,19,309] 0x59cad462ba30027f06e1b10e36730d958db8ec1baf78ee45c058fcae8cac45dcc6c8b837836b70212fdaf065683a30ce36bce03,
n 114 5 [30,26,883,31,32,19] 0xae8c0037c6ce61b2b1b72ce5ee076be5621c1457c6ced938163f1d95a039371db988baf73b0364e0225e3dc074619c6d79d510e033b6b7,
n 114 5 [846,30,26,31,32,19] 0x5746001be36730d958db8371170372b4071b03722f06ac195a0d51b5e706f06d6e2ce5746574636e636e63b06e45c07075,
n 114 5 [851,30,26,31,32,19] 0x159670027f1b3986cac6dcecb3c771d95a039371db9801f7967031ee03a30ce36bce0dcedadcc9e8cae8cadcc6dcc6c45d5,
n 114 6 [30,26,337,31,32,19] 0x5676f4659d4676e562ce3664ee659ce664e3659c3612fe656f30971b1582fcf1670c1fe64e0133c59c30cf99385eea35ee2b17b810e7310e1b0438374770438457f47706e2ce17b8ad7bb6c0870d837730370d88739817bc18b38bdc255f8b385ee2b83a3418ad7ba8c0870d887067830d8000905e087,
n 114 5 [26,31,312,32,19,321] 0xc9cb5c56bdcad465606a8872cf5011bf2ba32baad70cebce19cb3800af0672b1b70d9d81b8ec45c7657b622e3ba8671d917,
n 114 5 [30,26,312,32,19,330] 0x2ce5619cdb8ae8c0037c3619d7bb27730072f2ba32b730ce3b10e7622e3b2bdb1171d9170ceb5d79c09fbc0057ad72b2d7a3018373b6b7
]
def nb10 : Array Node := #[
n 114 5 [30,26,31,794,32,19] 0x5746004fe59cbdc162fcac6ddb8072f0d958db9cd7b8d9d88b8ecaf6c7621c28b79d9371d9170376e0237e3dc0746a887018daf38373b6b7,
n 114 5 [718,30,26,31,32,19] 0x5746004fe19ce60ce5636e7622e3b2b4070ce3b22e66aad72b2d755cd79c1b9db5b8b395d195d186c33b99d9173b22e035af5,
n 114 5 [840,30,26,31,32,19] 0x2b2ce001be3659d9386cac6dcec45c765680e4dc7645c00fbcb3818f701d18671b5e706e76d6e8ef465746567322e7645ced5,
n 114 6 [30,26,31,312,32,19] 0xacede8cb3a8cedcac59c13678b3880bf4770265e2ce1ec7d1dc2f751af7158bdc33993821c25079938671670bdc56bdc25c017b9da3b9172ce22e8ee7659c76db50e5650edb3b2b11710e45c21c7621cec0870670871d8338439175ae2ce2f70945e2ce17b8ad6bd196b8ad7ba8c0043817bad703717b8870375ae3b,
n 114 5 [322,30,26,31,32,19] 0x159670027f1b3986cac6dcecb3c771d95ed9d9371db9c1ab065683546c33aa833b3272cf1dcaf6caf6dcc6dcc6c0dc07583,
n 114 5 [701,30,26,31,32,19] 0xacb38006f8d96764e1b2b0010f3b1171d95a039371d9172ceaad72b2d754b5c6c1b9db5ba3b96764e5625cac4b8339173b22e7603aad7,
n 114 5 [902,30,26,31,19] 0x1b002ef732ce73002ef1b1673b002df22e59c45c00b7cec59c8b86cedcc761b22e731ee2cf532ea8b38f732e1ee0ceb5c6cb5c19c7b8d87b81bc19da0c0dc7b8ecac59e8ccba8c59caccb8ac19c4b8d84b833958d8ac0df6cedb606e5676a354ac7b8ad5a30f7,
n 114 6 [30,26,31,32,19,321] 0xbdc00997861df2f715af72b17b95af72ba32cea35ef46562ce362113c6c00265e21c36005dee659ce6005de3659c3612fe656f30971b159d8710f3b0009978871d8016f9172ce22e005be7659c76db50e5650edb3b2b1170d9db98ec3645ce604cbd7b8180000265ea35ee2bad1aa0ce2f70945e0cf51b540dc5ee12afc0dea3b,
n 114 4 [833,30,26,32,19] 0x36f46004fe4dc45c4dcdb8086f801f7967031ee03a300e4f6b71b3986cdbed8d9170d9371b0671b,
n 114 5 [30,26,1104,31,32,19] 0x2b2ce004fe36730d958db993c772cfb657b65636187bc6c43c771172cfb657b65636e63645c76007de59c0c7b80e8c338d86701a0c068303,
n 114 4 [963,30,31,32,19] 0x15d18013f9373989b958086f801f7967031ee03a300e4f5e73b1171d958971171d9373b0373b,
n 114 5 [30,26,31,734,32,19] 0x5659c0037d1dd9396712e5625cad939ccb38972b12e561b3b1171d95a0387e7f1d88722e3b22e007de59c0c7b80e8c0cb5c065ae033b6b7,
n 114 6 [1240,30,26,31,32,19] 0x15af72ba32cea35ef46562ce36005dee659ce6005de3659c3612fe656f30971b159d8016f9172ce22e005be7659c76db50e5650edb3b2b1170d9db98ec3645ce62f70009978ac0e8c062b5eea3030675ae365ae0ce063603037833b4181b8002f715af7518bdc439cc136786c30ff9cc438d84388b82fcf1d874bf11710e3b00132f,
n 114 5 [30,31,32,319,19,309] 0xb39d88baf78ee45db5d43eda03edc770027f15a870d8871b398db986c8b8ded8008781a0c06a81d406a80d51b5e7,
n 114 5 [30,26,31,319,19,317] 0x16715ed88776f46001be36730d9cc6dcc36e7b6a1d01c1c2bc013fa871d8d943b9ed80d7b81aa07501aa3619c068303,
n 114 5 [30,26,31,32,721,19] 0x8ee5659c0037d4621cac6ce61b10e1637c365636e7659db5c45d7b8ecad01c9b8edcc0d501af70905e063dc06a8daf38373b6b7
]
def nb11 : Array Node := #[
n 114 5 [706,30,26,31,32,19] 0xdb51ed8d9cc37b60021ea1c45cb3edd1a038d94391703540f6c06a8d86701a0c0d1dc57b74636e636e63b50e45c0ea075,
n 114 5 [836,30,26,31,32,19] 0x1970027f1b3986cac6dc079fe3b8ecad01c9b8edcc0d5031ee03546d79c1b9db5b8b3a8dcc6dcc6c45ea07503,
n 114 6 [30,26,31,32,319,19] 0x301f4770f6fe2ce0133d1dc38d78b3ed9db8bdc253f9dbed8b380438d993b9967399938d8b3b9887730870d8871b04385efb6f310fe636db50e8ee087094de8eea1c59c017b8021c36a1dcca1c3621ce6062cf564ea8b381a3bd57bd4bdc06bdc0c2f76d97b80db65eea833ad71b2d70670043a8741af78303287,
n 114 5 [719,30,26,31,32,19] 0x159670027f1b3986cac6dc1b88b81b95a038d81b917003ef2ce063dc074619c6c338d8044f837033278ee59e8cae8cac6c338d8671d91706e83,
n 114 5 [705,30,26,32,19] 0xdb80277d187751802779b747726e8ee45c3b88ba3b9370ee26edb50e6dca1db64dc6dc0c00b7ea1dd5002df03477a8db81d180c6deaa3030378326e83037031371b477730ee734771b0ee1b6df99b779b6c6cdb9cc45c6c9b86c45dcc4dc6d0619c0c19d063603,
n 114 5 [1177,30,26,31,32,19] 0x65ddb958d9cc365636ea1c8bb6b9172872b1b28722e06a818f701aa3619c0683031678eeeddb637e637e63b22ea1ea07503,
n 114 6 [30,26,31,32,19,309] 0x10e561887cac00099ebdc56009df471dd46009de568ee0099e1c5bc21c3621c6c10e3621c6dce3b9cc43b98dc770d84bf995bcc25c004cf10e7600002679176d821c2537b6c8b9588b86c439cc4386c8b9cc0c3f9f81c1af7418099781af7018016fd63baa005be068ef51581d180c5755181833ad71b2d70670043917418457f8303117,
n 114 4 [709,30,26,31,19] 0x1b2ce0015e7659db5c9b8edcc7baa1ee3619c6c1b9d8373b2b518ac6c338d8373b06e775158f7,
n 114 5 [30,708,26,31,32,19] 0x2b2ce004fe36730d958db9d9678ee3b2b40726e3b733272cf1dcac311795af70ce3619c6c1b9d8373b2ceac772ba32b546c338d8373b06e7603,
n 114 4 [947,26,31,32,19] 0x3dccc0037c6ce6bce3dc6dcecce3bb5b8f740726ed6ee606a81d4063dc0cb5c068303,
n 114 5 [30,26,31,32,767,19] 0x16776f1dddbd18006f8ac6ce61b7986de63603cff1dc7650e3b2873b26e3b7303540c396f80d7bd406a8daf38373b6b7,
n 114 6 [710,30,26,31,32,19] 0xac013be8e3ba8c013bcad1dc6c438db9c7739887731b8ee1b097f32b7984b80438004cf1db6d4395943b6c0439373b731d86c439cc0c00b7eb1dd5002df03477a8ac0e8c062baa8c0c19d6b8d96b833818d80c0de0ced0606e004397ba8c180f8ac30afa8d7b8ac0870d88739821c0026797baa0bf3c06188fd55ee03,
n 114 5 [30,26,32,325,19,330] 0x59c37e6bdd93b980057f98971b712ec9c0037c57e63b10e7622e7645c7622e25c022bc0cb5c06a81d406a80d53b6b7,
n 114 5 [30,26,31,325,19,317] 0x1671589710eede8c009fc4bf98db83127800dff30d9d88b8ec45cec8b8ec45c7645c4b80d7b81aa07501aa5ae033b6b7,
n 114 5 [30,26,31,32,766,19] 0x3272b2ce004fea310e563659c002bce6bdc365636e7622e3b10e0d7bc765680e4dc7645c0d501af70e41e063dc06a8daf38373b6b7,
n 114 5 [726,30,26,31,32,19] 0x25d4625fcce7e625fcc6dcec45c7625c022bfcc7645c0d50312e0354b5c0676d6e64e2b12f461bf3733b22e7645c0ea075
]
def nb12 : Array Node := #[
n 114 5 [730,30,26,31,32,19] 0x32e001be0eec9c365636e7622e3b2b40726e3b22e06a818f701aa36bce0dcedadc59d467322e7645ceea07503,
n 114 6 [30,26,31,32,325,19] 0x295f3270f23e2ce0533cc9c389f8b38973b717b8466f3b712e2ce010fe664e0870959e64fe62ce00bdc021ced1dc8b9671174773b16722e21c8b8438ec439d821c2f712e50e21d439d897117798438ede610e45c0c59eac9d516703477aaf7a97b80d7b8185ee12e5ee030972f7a810fe65aebdd6b81f980c0de0ced0606e063b,
n 114 5 [733,30,26,31,32,19] 0x5659c0037c339cc19cac6dcec45c765680e19c7645c00fbcb3818f701d1805af867019d8373b47764e59e8cae8cac36e619cec1b9d8372d7,
n 114 5 [1222,30,31,32,19] 0x1580277d1b2751802779580f3f937327738ee7332726f1dc4dc25fccade612e4dd01c0c00b7eac9d5002df0301e7faa0381d180d01eaa3030675ae4dcb5c19c0c4dcecc9c8bc771173273b8ee3b09750e5650e12e765622e733b26e3b399171373b2d706e0606e5ae7603,
n 114 5 [752,30,26,31,32,19] 0x65ddb95f99cfcdcde6567622e3b2b407f31d91703540c7b80d52d7019db5b8b3b2776e12e1b73f33b50e76a1ea07503,
n 114 6 [30,26,31,32,19,330] 0x439585faf2b12ebdc25c0533cad7b8ac0107e8d93a8c0107cacc9c0ca78871b0000653dcc25c10e12b3c25dcc560329e1813c21c7621cec10e7621cec8bb2711710e45ced938edb6a1caca1db6021c8b9d9cc21cec8b9cc0c3e7f81d57b96b8099781af70180177d593aa005de0664f51581d180c57551810ee65ae1283d6b81b980c0de0ced0606e063b,
n 114 4 [1211,30,26,31,19] 0x3659c002bcecb3b6b9371d9171eea87b8d8671b06e760dcec009fcb38ac6c338d8373b06e775158f7,
n 114 5 [30,751,26,31,32,19] 0x2b2ce001be3659d9386cac6dcec45c765680e4dc7645d1dcb3b272b1047e565ee3619c6c1b9d8373b2cf5011bf2ba32b546c338d8373b06e7603,
n 114 4 [1229,26,31,32,19] 0xf7330027f1b3364ebce3dc6dcec45dadc7ba039376b722e06a81d4063dc0cb5c068303,
n 114 5 [30,26,31,32,1135,19] 0x59ddbb2776f46004fe2b07764e1b7986de6367622e3b2871d9439d9371d91703540c2fdf80d7bd406a8daf38373b6b7,
n 114 6 [1102,30,26,31,32,19] 0xac0107e8d93a8c0107cacc9c10e00653c3612fe656f30971b159d8873b22ec9c45c439173b64e3b6da872b2876d9d9588b86c21c761b08722e06005df564ea8017781993d45607460315d546060ceb5c6cb5c19c0c6c0606f0676830370021cbdd460a57c5617f7d46bdc560194f00438ec4388b821d7baa09b3c0617f3d55ee03,
n 114 5 [725,26,31,32,19] 0x1ee76f4666a33b71ee007de36005dee66673002ef1b335e7097f31eef30971b0f73b002df22e6622e005be7666d6edb50e3dca1db6763dc45d79cedcdadd79c8b9cc0cedea66a9db81801f7d546063dc06a3a87b81bcd6b8d96bbcc0c6c0650f067683287036b7,
n 114 5 [355,30,26,31,32,19] 0xdba30027f1b3986f6c0043c079fe3b9da1bed9d9371db981aa07b603546d79c1b9db5b8b3bb78ee2ba3db731b731b28703830383,
n 114 5 [737,30,26,31,32,19] 0x4bd18013f83bb271b01dcf12e367622e3b12e0115e4dc7645c0d50312e03546d79c1b9db5b8b3bb764e2ba312ef322e7645cec0d6b81ad7,
n 114 6 [30,26,31,32,19,317] 0xbdc014cf5ee560000533c2fff8d800533c4386c0107dcddb9cc0107c6cedc2f7a3798466ff31b519d87b8f3b000a678871d8027791776e22e009de7676e17bd194384a7f50e774622e1b3b731d86c8b9cc0533c2ff797b80d7b818bdc0d7b81d5dbaabdea0bdea06a32f703aa8c0c19d6b8d96b833818d80c0de0ced0606e063b,
n 114 4 [1233,30,26,32,19] 0x36e1dc009fc9b88b89b9b7010df03540c7b80d526ed6e36730d9b7db1b22e1b26f50671b
]
def nb13 : Array Node := #[
n 114 5 [30,26,1188,31,32,19] 0xcb8013f8d9cc365636e2cf1dddbed95ed958d8708f1b10f1dc8bb6bed95ed958db98d9171d81aa063dc06a8d86701a0c068303,
n 114 4 [727,30,31,32,19] 0x1970027f26e731372b010df03540c7b80d526ebce7622e3b2b12e22e3b26f50373b,
n 114 5 [30,26,31,1079,32,19] 0x65c0037c59d93bb712e5625cad93b9800578972b12e561b3b1171d95a038600f1d88722e3b22e06a818f701d40cb5c065ae033b6b7,
n 114 6 [778,30,26,31,32,19] 0xbdc00533c6c0107dcddb9cc0107c6ddb86c25fccade612e362b3b004ef22eedc45c013bceddb8edb6a1caca1db6765622e1b3b731d86c8b9cc0d7b81d5dbaabdea0676f51597b80c565eea833ad71b2d7067031b0181bc19da0c0dc0c7600014cf087398295f0d8601f398871b0871170603e3b0e6fe22e21c7617b80d7baa2f7,
n 114 7 [30,26,31,32,19] 0x3b9f959dbaf7a31670ed5f4676ebdcac59c3bb78d993887731670eefee664e21c6c59cbdc25c43f98ac3bc7f984b97b8ac3bcf9da3b88722e2ce1debc8ba3b8873b1672f76d88750e2b0ef7ea1db65ee2b10e45c3621cece621cec3621c8b9cc3be7818b3af7aa3b877dfa8b3af7034775ef515af70351af70315af7aa8c21c19d7bad70d8828f5ae0ce10e1b0870375ef063b0c07f0606e10e3b,
n 115 5 [27,347,25,20,315,28] 0xd30a73e1840067d0dca1527d3152395e651cf8611ce43d356ea9c7380aef97cca39c2ae1e9d4036feaa9c00afe4ca8ae83,
n 115 5 [29,347,25,20,318,28] 0x552b70e184a9ca7315262f9801ffc1e1860f28348f0de0c02afcbe6583d30a73d74c036fc1efbc015fe995a7e643,
n 115 5 [29,27,771,25,20,28] 0xc30801c794e62bccaadc0ed7c2a9c91c1dbfca1670f359c02afe4ca8ae8348f94309990eb380aef9487e61ceadc86d343,
n 115 5 [759,29,27,25,20,28] 0x18610038f29cc579960d583aa0d52a2be984cda61cfa6569873e9806df870c38654e5f32f9b358321e98e7,
n 115 5 [1133,29,27,25,20,28] 0x18610019f29cc5f3003ff0b3860179e0057f265457430a73808e7aa743290fcd0da687861c30ab3f997cca830e7,
n 115 6 [29,27,347,25,20,28] 0x54ec3e6e173761aa704aeb7309cdd6508aacfe6a9de6ace52a70add86adc115b82f9f2a7109deace0453ca9c3b67ab3848ef348e2891d5b835c354156ec3aa1b8adc2237a1bd553aa9315ba4749d45017df80adc156e33d30b4ca9c48e11bbca9c247174fcda62a477980005f7e2b7,
n 115 5 [27,25,20,315,28,366] 0x2431ce56e1dd39c73aa70145f54e660033e86fe628e7299a93877152395e65836506cc1e60c05eb060057f265457,
n 115 5 [700,29,27,25,20,28] 0xc30800cf94e62f9801ff859c300bcf86ec964cba613369873e995a61ced31cf861c30aa786ea9e1b964cb2683218e7d3,
n 115 5 [712,29,27,20,28] 0x50ec3009be1004df61a8760783607ce1b2c0f06c3c8017fc1a87418017fe4a9d0c661dc20ee3343090ca9c73a870e72a74350e43574e0da6aa1a0ca337309cc66508a54fe6a1de654e550e2a0e4f29341972f30e72a18a1cfe643,
n 115 5 [844,29,27,25,20,28] 0x63b9b84a7315e6583660eb060057f2654571ce0ee39c3b8e70145f2f99439e0c05c6686ea9f9b95ccae707983c90c73877,
n 115 6 [29,27,25,20,315,28] 0x15b8cc25cf820353c66adc154ec3009be1004df61aa704091caeb7309cdd600153c257f9238a91ca2472a472f9aa779a47f32953c1839c36418361e4261fe60d5ba0c0453f2add9002ff8354e83002ffc953c1a4c539429d270628e719891c196f8cc73820153d23a1800000a9ef348e28e7f30e75448e11bbd51ce83
]
def nb14 : Array Node := #[
n 115 4 [704,29,27,25,20] 0x579a1ba0d52c9940473d53a19487e686d3430b0c12c9960f3079d343d343,
n 115 5 [29,27,1118,25,20,28] 0xc30800cf94e62f9801ff843faf855bc3754f0dd53c9964cb078618386e8354f265932b28614e7011cf54e86521f9a1b4c86d343,
n 115 4 [820,29,25,20,28] 0x18610038f29cd15f6c00ffd0c29ce0239ea9d0ca43f383660ea8354be683430e7,
n 115 5 [29,27,25,20,28,1203] 0x2a9dcdca9dcdd5395e629cc579943d47a0d5bc1b307583002bf932a2ba183b90c1dd0c0473d53a19487e686d343,
n 115 5 [763,29,27,25,20,28] 0x31c0067ca7315e6583660eb060057f265457430a73808e7aa743290fcd0da686c3437f32f9960f30790e7,
n 115 6 [857,29,27,25,20,28] 0x153b0c026f840137d86a9c12badcc273759422a472f9aa779a47f32953c1839c36418361e400bfe0d53a0c00bff254f069314e50a749c18a86330ee1077198123800153c543f3218a91de686ae9c1b4d54341ab7618302f042577b0d5b820048e2a4779891d5ba0c17cfb21dcbd06add900054f,
n 115 5 [29,27,25,20,366,351] 0x4cd23953e1f370038f2bccbe62f995e653341ab783660ea8354a8ae661dd39c8605fbe0067c3b97ccbe7583017,
n 115 5 [29,27,25,848,20,28] 0x86e10038fc3247095394e62bcc548e161bcb06cc1805e78055fc1ab705f7e832a2ba184cc870dc0517c39d5ba19487e686d343,
n 115 5 [940,29,27,25,20,28] 0x30ccf0ccca7317cc00ffe0d98300bcf00abf932a2b8e70771ce1dc39c3b97cca1cf0602e099e195397ccbe7983cc190c3b8e7,
n 115 6 [29,27,25,20,28,366] 0x48f0dc277fc3754e0c0bca9c0353e1b84ecf86e15b99b9b8335fe6ea9c67e691fcc91c548e5123856e667348ee65331559fcd53bcd59ca54f06ade0cadd956f9056f0656ec8ccade0f286f06a9d0686f92a783498a72853a4c002b702470ee54e247065be54e1238a1dfcc1dc548ef30add06add50ee83,
n 115 5 [29,25,326,20,318,28] 0x10a72b70e184a9e0f0c307941a4786f060057f26160714f268af270dc00ffc54309990da6430e7431ce430e7218e7,
n 115 5 [29,27,326,20,307,28] 0x24c2c0f8610038f2a7f3c30f98b26adeb3f980e6f8429f0e4c53a2b8278f8055fa0d0c29cf264348e861ce8639c861ced343,
n 115 5 [29,27,25,1064,20,28] 0x61840067d5b82c47850dca73155380e6fbcd5b942ce1e5538015fa0d23b254574309990c39c8691c28e7a194861ced343,
n 115 5 [1158,29,27,25,20,28] 0x61840067e4c3d69379c9c1853c1eda0c53c9f9a2ba184cc861ce8726430e769a1870c38686e2c9f9b229e0d0c73a18e7,
n 115 5 [870,29,27,25,20,28] 0x618400e3ca732943801ff859c300bcf00abf932a2ba184cc861ce86521873b4d0f0c38612a779a0c73a18e743,
n 115 6 [29,27,25,326,20,28] 0x54ec3e6e17376180add86adc115b82d6f43709efe54e0453d0dc3adf953856e0ab775c98526ace2470657eacf2654e02b70453e185382add8629d0dc56e11b3d0dc539538004a1f002b7083b8cd0c2432a71cf0dc39ca9d0d0dc73a471ce48e4348e86123a4c91c86932471ce15b8a769a47d3430a7
]
def nb15 : Array Node := #[
n 115 5 [754,29,27,25,20,28] 0xc30800cf94e62f9801ffc1ab07583002bf932a2ba184cd0c0473d53a19487e6032df54309984ce1baa786ea9fccbe65660ead3,
n 115 5 [865,29,27,25,20,28] 0x18610038f29cca50f59cb0614f0629e0c00afe0c29ca8613321873a194861ced3430f587aca9e1bd6749b30629c73a18e743,
n 115 5 [713,29,27,25,20] 0x28024ff98c7798024f950df286f0631d0686f90771f83498a72853a4e0c543002ff1ce31c39c00bfd0d0dc738a87e6431473bcd0d5d38369aa86830a1be18c761a1b84638293eb2bad2612b0d061c8283c3642d3334319b4c243,
n 115 6 [29,27,25,20,318,28] 0x2b70114f0a99eadc1015b82add86000adc27375942287d8f2800453d238a0093fe70dde60093e543783055bb0d5b82008a7ab7c8000229f069315b846cf49c18a86330ee107719a1848613e7d0c00229e91c86005fe39e1b8738017fa1a1b8e7150fcc8628e779856f06d3088dfa68683,
n 115 4 [860,29,27,20,28] 0x1861c3059c300bcf002bf4309990c39c86d3435273315e62a4ca39c543,
n 115 5 [29,800,27,25,20,28] 0x18610019f29cc5f3003ff0b3860179e0057f265457330998553c3754f0dca1ef7ca48f9418e70998e754e1cf0dcbe651ce0257f51ce43,
n 115 4 [1238,27,25,20,28] 0x186102fdf29cc05cfde65080be1805e78015f81befa2ba183b90c39d0c7390ca86d343,
n 115 5 [29,27,25,1081,20,28] 0xc30e1bac3d612a7acf0dfcc3d7e759de70dc50b3860179f0dd90a75429fcd0c266430e743102fe4348e39c861ced343,
n 115 6 [795,29,27,25,20,28] 0x2b7055bb0e1b82575b984e6eb28450049ff386ef30049f2a1bab707386c82add862b700229eca4c539429d279150c661dc20ee3343090c00bfc73c370e7002ff434371ce2a1f990c51cef343574f2d354056e0ab7618056e48ef305ade284d4f79a4714008a792387382f9f2184fdf0e748e43,
n 115 5 [1141,27,25,20,28] 0x153b0c026f840137d86a9d39caeb7309cdd65080b9fab3f9aa779ab3940473e0d39c0be180ba73c1b0c0b8017fc1aa7418017f817011cf83498a72853a4e0c05cfd0dd61dc20eeeb43090d59c73aa70e756743011cf1cef343290de639c05cfd0d07a605da68343017,
n 115 5 [1231,29,27,25,20,28] 0x18610038f930f5a4fcc00ffc2ce1805e7c37a801e7c9f9a184cc861ce8726430e769a1e1870c254f59e1b8be7268343d343d3,
n 115 5 [29,27,20,307,28,329] 0x8be656ee6a4fe759c00ffeb3f5801c7953c1b283660f283660c02afc7390c39c1dd0dcc8691d0c39c86d343,
n 115 5 [781,29,27,25,20,28] 0x18ee6e1f339f9b9f9801ffc1b30758300abf83f30189f4309990c39d0c7390c39da686eb2a7acfcdc5f37383cc1e50c3ba1877,
n 115 6 [29,27,25,20,307,28] 0x2b77584def0406a7bad5b8359d86023bc2011dec3ace08123f9bac48e0d6bdd7e6081fdf48e500007f7e0c1ce1b20c1b0f22123f306add060229f956ec8024fc1d67418024fe559c247f30a70657e29e0de686330ee107719801fdf09bbe48e4348e862474348e8639eb3873a471ce091c73a1bcc91d0c73bcd0d5d38369aa8683,
n 115 4 [792,29,27,25,20] 0x28c7ace86f060057f265932a1873a194861ced3430b0c12c9960f3079d343d343,
n 115 5 [29,27,786,25,20,28] 0x30c20071e53994a1c00ffc2137fc2adca9e1bd67932c9960f0c3070de0c00afe4cb265650c266430e743290c73a1b4c86d343
]
def nb16 : Array Node := #[
n 115 4 [1032,29,25,20,28] 0xc30800cf94e68afb6007fe8613321873a1948639e0d983aa0d52bcc73a18e743,
n 115 5 [29,27,25,20,28,938] 0x154ee6eacee6f59ca7314e650177face509c5e8356f06cc1d60c02afe4ca8ae861ce4307721873a194861ced343,
n 115 5 [818,29,27,25,20,28] 0x18e0071e50a9380bbfd672c1b30758300abf932a2ba184cc861ce86521873b4d0d8654ef383cc1e473a18e743,
n 115 6 [1150,29,27,25,20,28] 0x56761808ef080477b0eb382575b984e6eb0247001fdf8307386c8306c3c8024fc1d67418024fe559e0d2629ca14e9383150c661dc20ee3343090d23a18e7ace1ce91c73a1ab38e71491c862923873aba706d3550d06add860ac3c10fb9ec356e080007f7cadd060b5bd91049e8356ec848e4348e1ce247,
n 115 5 [29,27,25,20,329,351] 0x3d691ca9f0f9b800cff5b9a938a0677e00e3dcfad06ade0d983ca0d9730189f430e7431ce431ce861ce8639c861ced343,
n 115 5 [29,27,25,811,20,28] 0x2a70800cfe19238559ca731553801ffbcd5b960d98300bcf002bf8356e1287d0654574309990c39c8691c1af7a194861ced343,
n 115 5 [785,29,27,25,20,28] 0x61f5e1bace7e6e6f37383660c02f3c00afe0fcc0627d0c1dc861ce8639c861ced34307af0d59c573f3cc1e60d0c73a18e7,
n 115 6 [29,27,25,20,28,329] 0x48ea9c26bfaa7ace0ac3d59c0353d538809f54e15bf5b9b833cfe6e0015b8123b9ab3891c1ad7ab3b9953c1ab7832b7655be415bc195bb2eb2b783ca1bc1aa741a1be4a9c247730a756e29e0ce639d238e724721a4743123856fd60ee91c3ba1f590ca9c73c370e72a7434371ce73247219cc91c39d5d38369aa8683,
n 115 5 [810,29,27,25,20,28] 0xc3330019f29cc579960d983ac18015fc99515c59ccd0c0473d53a19487e686d343070ccd0df9baa7f32f9960eb0750e7,
n 115 5 [852,29,25,20,28] 0x6db0f9b85cdd87b60667e575b984e6eb28515c0127fcf6de60093e500bcf4319877083b8cd0c243002ff1cfb61ce005fe860179e39d15d0fcc868ae39de706c3c85961c18199fe5cde0f6d06e6f900bcf83798a72853bce0ca830e7aa1aa1cf0643,
n 115 5 [813,29,27,25,20,28] 0x30fac0067c071ffaca02eff59cb06cc1d60c02afe4ca8ae860ee430e743290c39da6860e1f5953f37acef38314f0629c73a18e743,
n 115 6 [29,27,25,20,28,351] 0x353d5b840adc00006a784d1f2800353c91c2b7c339833cf732e18a011dfe7cdde6011de573700d4f09a5e56e8356f060ade0f2c32b7cc1b0f2adf307cdd06ade0f2e6f069314e50a749c18a86134fd0c001a9e48e15be183b8335f0ee878643004df1cfcdc39c0137d0dcdc738a87e6431473bcd0d5d38369aa8683,
n 115 4 [815,29,27,20,28] 0x63819dfc1b307583002bf4309990c39c86d3435273315e62a4ca39c543,
n 115 5 [29,816,27,25,20,28] 0xc70019f29cc579960d983ac18015fc99515ccc266143754fcdca1c57ca91e0f30791ce1331cea9c7380a2f97cca1cf0751ce43,
n 115 4 [906,27,25,20,28] 0x18e05fbe53980b9ff9801ffc180bc1826878015f81befa2ba183b90c39d0c7390ca86d343,
n 115 5 [29,27,25,1065,20,28] 0x31dcddd61eb0953d67e6fe61ebf3acfe6007fe2c1b307541b2836429e0d0c266430e7430a79e4348e39c861ced343
]
def nb17 : Array Node := #[
n 115 6 [830,29,27,25,20,28] 0x2b7000d4f2badcc27375942280477f9f37798047795cde0c12b76412b783cab7cc1f3741ab783cb9bc1a4c539429d27062a18cc3b841dc66861218026f8e7e6e1ce009be86e6e39c543f3218a39de686ae9c1b4d543418000353c91de60ac3c5099def348e2856ecab7418add238738302f21873af0e748e43,
n 115 7 [29,27,25,20,28] 0x2b76184c0fe6e084d9fe6ec32b704addd691dcc10963ee6eb2b70425979559d23f995384e6ff356748e52a756f060ab7cb0d5be4156f06c309cff943756f0654e13abe0d0dd5be4a9c91d26adc538a1d6bc53a4c91c52b719a470ee084dcf0ee332b70427c7a1953a471ce86e13fbc73953a474343748e39c548e86f348e862a471cef32b75523e9a0c266fe9aa56e83,
n 116 4 [242,93,249,46,50] 0xb76b0048fae5b5d5738b7072cf236bcb11ae716e4626e0001e0eafed61dc5b87707a9f66a0033dd5e7,
n 116 5 [24,242,33,93,46,50] 0x5bb58024791b5e588d738b723736b4cee785c5b8027f89b8774ced61dc5b87701cbf748ca3b983b8035fae5b5d5738b767723a80007d5cc163fd59,
n 116 5 [40,242,33,249,46,50] 0x5bb580247d72daeab9c5bb3b8676b4ce0ce2df0b86713714e99dac538b714e0139ecd4006786714ebce46d796235ce2dc8ea460001e0f1de0b1fc8dd,
n 116 4 [1075,40,24,33,46] 0x339ccb9c5bb3b867735e7230771183b91d48c0003c0123c5bb589b8676b66a15dd236b,
n 116 5 [40,24,33,821,46,50] 0x5bb5e59ac2b57b5b5716e044fe01f3c33b5a6706716e009fe26f5cb6baae716eceec867735e7236bcb1183b91f4460ee475230000f,
n 116 5 [1119,40,24,33,46,50] 0x2ddac0123c9b90389b8b70140fae5b5d5738b7677a853937236bcb1183b88c1dc8ea460001ed699dad338b7c2e2df0b833b3514ee91877,
n 116 6 [40,24,242,33,46,50] 0x35735851c5b9ac9b933a076b62726726ed626ec2ee62dce6c2e4dc2dc3572676ae6b1ab9470b700a3b0b8035f0670aebe26e0b13c19c01af89bd4d61476ae6b051cb9ea2dd52e71abd419c6ae0dd7c19ea26e00019e46cb00067b576591b588c2dc028eb9c4673000678377f399189b803570000cf,
n 116 4 [24,93,46,145,125] 0x3983b800cf16ec2e5ce16eb9c4dc00b3dd0036f16e08e8df214ecab95d7677cab9,
n 116 4 [65,24,33,93,145] 0xe8776b0ee736b137caacaac853e43b85b97385b973e17004ff5d7677,
n 116 5 [24,33,93,46,50,145] 0xd60ee16e5ce0ae3c0123dd0ee6ae11c00b3c5b823a370ee73006bee7960aebdcf0b8b7004ff137caac82be575d9df2ab214f9,
n 116 5 [40,24,93,249,46,50] 0x5bb580247b9e5b5b9ae716e009fe19daf2c19d738b70ce4dc19ca38a7cb6b14eb9c29c5bb219c53af38776bcb0ee2dc1dd73b983b800cf741573c163f877,
n 116 5 [974,40,24,33,46,50] 0x5bb5802478676b4ce0ce2dc013ff20af90b22dc056bc33e48daf2c460ee23077234b11e72daf2dac5bae716eb9c4ddcc33aae87723,
n 116 4 [65,40,24,93,125] 0x1377335853b2ae5cc1ddaddae6b916ec2e5ce16e81d75d9dc3b85ba67,
n 116 5 [40,24,93,46,50,125] 0x6b16ec2e16e0b4bc054bc4ddccd5d03801b78b72075cf90a76415f2baecef9572e60ee0033c155bc15d787716e0eeb9ddae6b9
]
def nb18 : Array Node := #[
n 116 5 [40,24,33,1054,46,50] 0x32daf2daf2daf2dac2dc9bb5a671373989b9cc9be415f216415d5649baf3f48ddd077741ddd0777447d,
n 116 4 [65,40,24,33,478] 0x9be556429f2eb983b823e6b95ce16e5ce81c013fd75d9dc3b85b847,
n 116 5 [40,24,33,46,50,478] 0x1ad7385b9738262f0048f26e7362773c2e2dc013ff2ab20af95d7677c853e7a0ee46e1dc5b83b91b83b91be6b9,
n 116 4 [487,40,24,33,367] 0x30b8b7004ff5d7677c853e45bb58b76b73077237cd722ddac5bb589bb980247e6b9743b847,
n 116 5 [487,40,24,33,46,50] 0xb76b08c5e2ddcd89dcf0b8b7004ffc82be575d9df214f90ee46e1dc5b83b91b83b91be6b9658b75ce2dd7389bb9a07ae6b9743b847,
n 116 5 [40,24,33,93,50,367] 0x3585bae716eb9f2c2317e5b57c2e2dc013fdcf2d33b989baebb3be415d95590a7c8b70775ce1dd33e587775cc3b81ecfae6b9,
n 116 5 [65,40,24,33,93,50] 0x3576b04c5ed6e6d60b4bdcc4df20aecaac853e43bb582b8f0eeeb987701cbf5cd73965ce16e5cf85c013fd75d9dc3b85bae7,
n 116 6 [40,24,33,93,46,50] 0x2dd960d5fcd60e2fd962dcd6d5d961ef3cd60b37d96d5cd6001f3c51c2dc4047973b9933800a3c1b47933b99ac00def9cd85c0051e00019f935857cb05735e59615cb9f22dd92e70ae16f90fa5f9a947541627d726ae00147b9853836af14f9398776580033c221fb2c3b9ac003e783b85b80033c0006be730000cf0eea80033c1bbfaa1dd9,
n 116 4 [65,40,24,33,440] 0x26ed6006df565526ebcfd237749bb9ba23e973e585b937004ff0310fcee4ce16fd,
n 116 5 [40,24,33,46,50,440] 0x6b2e728e16e0a73c054bc9bb1389bb1389b8b7004ffab2a82be42b8b7677015af5e7e91bba46fd6d716ee937737447d,
n 116 5 [65,234,40,24,33,50] 0x26ed6006df9057649baf3f48ddd26ee6e88fa048be0a73dad03937083ffcd735077cb0b726ee616e15d9df6b85bf45b800678b7,
n 116 6 [234,40,24,33,46,50] 0x2dd960e27cd614716e6b26e4ce81dad89c99c9bb589b807cf26e01470b7c9ac2be582b9ac0a3857c85b800d47e419c539370a7067c89bf5968ddac8dd97d35800007cf13700f9e73e93775523c88d5eb2d5c99c00f9e157bc99dab9ac0006780147903807cf13700f9e40e00a3c4dc28e007cf00d4780147,
n 116 5 [40,24,33,46,145,125] 0x1af2c00678b76172e70b75ce26e99d03801b7e1720716f90a7655caebb3be429f39611c00b3dd16e08e8dc08fbc15d791be6b9,
n 116 4 [65,561,40,24,33] 0x15af5e708e0ee4deb9ae4e75cd72e8470ee2dc9b80a07aebb3b8770b72e70b76b,
n 116 5 [561,40,24,33,46,50] 0xb70711e0091e0fede99c4dc5b80a07e415f2baecee02b5ebce1dc8dc3b8b707723707726f5cd726bcb4ce2dd738b75ce73ae6b97423877,
n 116 4 [65,314,24,33,145] 0x13739937cd405c056bd79dd0eed6e64ddcc9b80d57e42b87716e0221e2dc9bb985b8576772e7
]
def nb19 : Array Node := #[
n 116 5 [65,40,24,33,145] 0x9b8388f26ee6d67304c5ee64dcd79359abaa6b3576419c539370a706700d5c00b3ce60129f0571e7308e4dc00b3d50094fb575400129f0b71475ce6b16e73c2e4dd85ce62dc9b85bb2b9c2b973b22dc15c0129f08e16e0d37c5bae7002cf,
n 116 5 [65,40,24,33,46,145] 0x122f9476b26e7313739937cab90aec82b9375e7e80167823801679377326f5cd7251d96d616ee64ddcc9be42be42b800cf65847,
n 116 5 [40,24,33,826,46,50] 0xcb6b0152fcb6bcb6b0b726e40e26e7313739937c82be575c0273f2ab24dd79fa46ee823ba08ee937737447d,
n 116 6 [40,24,33,46,50,145] 0x19eb9c51c5b807cf0b71475ce1597d7386ae115bc1c1fb57658d5c9b86fef26ee600a3ce60b37dcc9b8014786af96c4e0debd03937cb1376177316e7361726e16f96af935755abd41abe42bb2cd5c2be59615cb9f22dd92e70ae16f906714e4dc29c19c003570000cf46e16e11d7382385ba375ce46e73000678443f3984726e46ea80033dabaa11d9,
n 116 5 [942,40,24,33,46,50] 0x5bb5802478676b4ce0ce2dc013feb96d755ce2dd9dc33b9af3f48ddd08e0221e056bee7d0198faf5af2daf2d738b75ce2dc4dc33b9b229ea23,
n 116 6 [40,24,33,249,46,50] 0x35735851c06aecb6ae6b1ab9472e700a385b86726700147b572670ced60cec2e01470b700d5c53851dab9ac1472e714e2dc29cb9c6ae0000a3c00d5dac8dd97d6b742dc3bae70770b7eae7742c9ff48c006788c162791f40033c0028f0ce0ee0dabc3bf419c35714e2306ebe47d0a7,
n 116 4 [65,40,24,33,659] 0x1376b398a7645380ad7af3f48ddd0777447d16e0091ed796c2e4dc0c43f2c2fd01cbf,
n 116 5 [40,24,33,46,50,659] 0xd62dc07b3d85c15778024793762713762713720726e29d90a7057c857c804e780ad7af3f48ddd237741ddd0777447d,
n 116 5 [65,229,40,24,33,50] 0x9bb5801b7e415d926ebcfd237741ddd11f40917c1577b59cf229f229c23f4166bc054bc0c7fb0b937c857cb0bf4072fc5b80147e17,
n 116 6 [229,40,24,33,46,50] 0x30bb2c1b679ac28f85cd64dc99f13b5b139339373580a3800a3f26b0af960ae6b028e15f2c2e00035f06714e4dc29c19f226fd658476b23765f4d6007cf00a3b0b80051e4dc1dc0def877e93775523c88d5eb2d5d9601bdf0fa7ecb6ae6b001478001470a700035f0007cf037be08e0033dd,
n 116 4 [65,374,40,24,33] 0x190a7c815afb9ba23e89ba077314f914f907716e81c013fd75f3b933f40443c5bb0b8b7,
n 116 5 [374,40,24,33,46,50] 0x16e0d47c0123dcd89dcf0b8b7004ffc82be575d9df214f90564fcb757380887815afb9ba23e9ad33e5e1716f85c5b89ba077314f914f9077,
n 116 4 [65,40,24,339,125] 0x4ddccd6e60313e15d90afd077741ddd11f5cdac0503c2df215f2c2fd01cbf,
n 116 5 [65,40,24,33,125] 0xd5f26b3570a7358d5c00e5f40e14ed5c53e400dbfa0d47fa1ddac1dc1317877e9ac00e5f40e0ee0b4bc3bf503baa91e446af59001cbec2e28e000e5f40ec2e0d3fd338b740e16ecae70ae5cec8b70ae4ce0ee2dfa16e0ee99dd,
n 116 5 [65,40,24,33,46,125] 0x245f28ed64dc00dbc81f13e429f215d90570a7cf41ddd077741ddd11f4a3b5b2c5b80147933a07c857c8570efd0efd,
n 116 5 [40,24,33,789,46,50] 0x16ed60091ecb4ced6c2e4dc81c4dc81c4dc81c9be415f2baecef90a7649baf3f48ddd077741ddd0777447d
]
def nb20 : Array Node := #[
n 116 6 [40,24,33,46,50,125] 0x51e2dc51f0b81bdf61714716e1f53c5b86ae0d2bc1a67b57267000d5c000a3f13b0ba0716e40ec2f89c2df2d5f26ae14ed5c538357c8572673570af92670ae5cf916ec9738570b7000a3d03853b5714f9627e8584fe8770019e0ee0b37c3bf40033c3574ce46e0debc23f533ba16e1dd7383b85bf4b9c0028f40e0ee0da3c3bf503baa91e446af59,
n 116 6 [40,24,33,50,367] 0xa3b576b0147617001470b703570048f3570152f0d5c28e106af92e701abe4d5c0123c6ae15c6af901ecf06706ae29c19c051c2dc0051cb9c0d5c054bcd5c0123c35701ecf39857df0ee26e0e2fc3b9cc07b3c4dc0d5d935754147,
n 116 5 [65,40,314,24,33,50] 0x4ddac00dbf20aec9375e76ae28ed6e64ddcc9be42be42b8776b069be1ddcc1dc9bd7202eee585b937730b70aecee5ce1dc5b8110f,
n 116 4 [65,40,24,1052,50] 0x4ddac00dbf20af9015af5e7e91bba0eee88fb9616e0281e4dea15ea0281fd057ef,
n 116 5 [430,65,40,24,33,50] 0x26ed6006df9057649baf3f48ddd26ee6e88fb9616e4ddcc2dc2bb3bed716fd0539e01cbe4dc40c7937cd7350772e7,
n 116 5 [65,40,24,33,339,50] 0x1ab8a3b5b9b5834ff73137c82be42bb20aee60313fd237741ddd0777447d0152f0b773c2e013ff215f2c2fd01cbf,
n 116 4 [65,1225,24,33,50] 0x9bb5801b781705701726ebcfd237741ddd11f72c0443c9bb98088785701d2f0ee0221fd,
n 116 5 [198,65,40,24,33,50] 0x1376b0036fc82bb24dd79fa46ee83bba23e80a97818ffc2e4df215f2c2fd01cbf055ded673c8a7c8a70253fd0e3bfd0b7,
n 116 6 [65,40,24,33,50] 0xd5cd66ae0d33d0380d5f23570ae3570ae357c8072f833835714e0ce006ae6b3570707e11c35700e5f398129f0ee26e0d5fc3b9cc0397c4dc0d5d93575451d9051c00397ce61f47f0b89b8819fc2e7300e5f1370357057357643570129f077103fe2ddd0b01e2dc1dc04a7dd,
n 116 5 [40,314,24,33,46,50] 0x5bb58024793720713716e009ff9057c85716ecee02b5ebcf96d796d62dc0253ee64ddcc9be42be42b8776bcb0ee2dc3b80887b983b937ae405dd,
n 116 5 [40,24,33,339,46,50] 0x99dac054bd33b5b2c5b80397dcdad33b9e17730140f137c82be42bb20aec82bb980c4ff48ddd077741ddd0777447d,
n 116 6 [65,40,24,33,46,50] 0xa380d5dad89c1a57a0726ed626e0db3c9b8051c072f937c9acd5c15cd6051c2b8d5c51f2357c8338a726e14e0ce03576b23708ade11fad6e8389fe8051c094fba730ee4dc1dce7d26eeaa47911aa028e01ab801479cc0def89b8770f398028f1370d5c15ca3b23570019e0ee01f3dd0e03e0ee0033dd,
n 116 7 [40,24,33,46,50] 0xd5d9620abc39af9aca387aef659ab9acd5c99c0147a07358547f40e4ce6ae6b0ab1e4dd85c51c2dc51d85c01479370b76af9359470aecb6ae15cd651f2cb28e15cb9ca3e42dca3e4b9ca38570b70028f06728e29c4dc2c4f8a70670028f13735765800cf08e6b0b07e11d966ae6b0f9dfd0b71472e71470b70019fd2e70028f39800cf0ee26e1607c3b9cc0067f44dcd5d50019e46c8846f235451d9,
n 117 4 [124,96,136,22,56] 0x171ae01b5e9635db392c0bf5a59191b88c0b9991a591a33826578d701daf02e6614b01dafb0e63000ef,
n 117 4 [124,38,96,22,67] 0x2ea0e4b11f672302e66472696d9d2605fae4c19c0dd2da605ccf4c8da6011fed38b,
n 117 5 [48,124,38,96,22,56] 0x2e35c036bc8c8dc4605ccc8e4c6bb6749817eb93067d36ce35da605ccf4c8da600efed3b0e9635c178792c0bf1a591a5a33a5c982a5f4b037
]
def nb21 : Array Node := #[
n 117 5 [36,124,38,136,22,56] 0xb8d700daf4b1aed9c9605fad2c338d76ce0ce05fac33a4c1bb671ae06e05ccc1ba581bac3837000ef232371181733234b234670517f054be46d3,
n 117 4 [254,124,38,22,67] 0x175074b93067498176070086f4b698174e701f5f000ef6ce2302fc623930ce471623d3,
n 117 4 [36,38,471,22,67] 0x17507258047ff673302e6605e4d2c1ba4c0bf5c980fbfa588da605ccc8d8c46d323,
n 117 4 [579,36,38,22,67] 0xba83a5807278374b025af6074b11b4c0b9988da646960dd2c1b998173302e9323d323d3,
n 117 5 [36,124,38,22,67] 0x2eecfc696a0eece05c97266ce19d2c19cd9e4d2d26eb40e05c81dd72602e164b00043fc16338b02e011fe330b0178b498354f598239f49c5acc1b0792c8db388c96010ff23198043fe438cc8c0b88d26010ff05e1e93230670487,
n 117 5 [36,124,38,22,56,67] 0x1ae05d41c05dc605e4c19d26b3498176070374b05c58047f998173302f2766001de9623f2e468ce2302e66230cf2646d3,
n 117 5 [36,48,38,471,22,56] 0x2ee30d7ece35fb3998173302f2635db3a4c0bf5c9acd2c6b8239f25817e34b8b2581ba59191b88c0b9991b188da6469623d3,
n 117 5 [579,36,48,38,22,56] 0x5c6b806d7fdacc6b812d7b03a58d706a9e4b02fc64b0374b23237118173311b4c8d2c47a635db38d76ce6605ccc0ba4d2c1ba583723d323d3,
n 117 5 [1155,36,48,38,22,56] 0x2fc601b5f26b3498176074b4592d164b930ce96466311817331186793234b11b186b998173302f2767276606e9716d32363,
n 117 6 [36,48,124,38,22,56] 0xbbb3f18d771bb38170d793367b31aeb3367931ae9375a0702e40eeb930170b0d70a7fe6ce02dfc35c2cd9c48701790e330b017b0e930a3deb304ede93b0eb34b90e9648706abf21c1ac7a58d725a83c8701790ea0e9605c960ce48706b3e0ce96930797230d746ed9c8dc35c8db388c6679790e332302e23499e5c1adfa4c8c19c00493e4b0797,
n 117 4 [48,96,199,197,56] 0x24c6bb6793d36ce35f4e4da761c6b8470726f0674e711b03a5a2c9606e960dc97a7164b8b,
n 117 5 [48,38,96,22,199,56] 0x69b671afa66635fb39980b8d708e02f3e23d3058474e7931aed9e4f4d2761e4ccc143fc9833a5a2c0dc97a6968b4b8b258474b0374b,
n 117 4 [36,96,136,22,67] 0x2ea0e0dc960dd268b9306e0cfd9c33817330cf260cf1603b5e35da605ccf4e4da71623,
n 117 5 [36,48,96,136,22,56] 0x2e35c036be4c6bb6749817eb930cec4e0ce05ccc33c9833c8706e35c134f81b817e306e4b0ce0dc003bf4db38d76981733d39369f971180ed782a5fd3,
n 117 4 [501,342,36,38,22] 0x12605fae4c8c0b9988da64635d161ae6ce8b230289f4b02e6696b3934bd32591a5c58d74b,
n 117 5 [501,36,48,38,22,56] 0x5c6b806d7c98d76ce9302fd7260df3c6b8047f81ae7973807278679323237118173311b4c8f4c47a635fb38d7ece6605ccc0bc9867930ce4bd323d323
]
def nb22 : Array Node := #[
n 117 5 [36,48,38,96,22,67] 0x175070d7ece35fb3998173302f2635db3a4c0bf5c983392f8d1605e2e438239f008ff9304d3f27a6d9c6bb4c0b99e988e4f4c063fe9c582f0fd3,
n 117 5 [342,36,48,38,96,22] 0xcc0b998179302fd7260ce9605cb9c1be792e43a581ba5e981733d311c9e98182f4b06e97a635c0b806d7f670d7767367938b3670d7d3,
n 117 5 [36,48,96,22,197,56] 0x931aed9e4fac6bf67eb0171ae81c0603c19e4c1681d81d2d164b03725a2d2e2c9717a6d9c6be9c9b4fcb800578287fd311a58374bd3,
n 117 4 [1171,36,38,22,56] 0x331ae0975f2640e93336072323711f59988da646011fe35d2c05ccd2d672697a64b23,
n 117 5 [36,48,38,22,796,56] 0x6b805bf85998d7ece6602f2640f2619d2666c0e9635c023fc425f92e43a5a2c9606e97a608fa646d3eb4e793698238374bd3,
n 117 5 [875,36,48,38,22,56] 0x2e35c036be4c81d2640f26968b25a2c9606e97a608ed3047d393698238374bd31afd9c6bf6719833c9a074b8b4b8b11e9847,
n 117 5 [802,36,48,38,22,56] 0x5dc605e4d669302fd726968b25a2c9606e97a6636981733d3936998c1ba5e986b998173302e0cf27669716971623d363,
n 117 6 [36,48,38,96,22,56] 0x2eecfc635dc6ece05c35c2c35c2957bb3800b7f058cc2a8780b828af198580bc99b3961c00eefa4dd65870709eeb9301707974b086de971635d160e1be2d2c6b92d41e2c0ba2d41d2c05e2c2a77c5a5c87258276f4b8b487161e4c0dc23cf8374b49e986b9e5c005bfb4c667970701e33d30170005bfa4c1e5f4c9679706b7e4bd3037,
n 117 5 [36,48,38,199,197,56] 0x6635db399f5b671afd602e6761db39038d749f5a076074b4592c0dd2c1b92c1ba581ba58d70476ce6611d39c460977e0a1fc11c1ba5837,
n 117 5 [1215,36,48,38,22,56] 0x198d7ece6619d660ce67d619d2d164b4592c0dd2f4c11da7d69ce11da619d2c1ba5e98d76ce35db380b99f5a4d2c1ba583711847d3,
n 117 6 [36,48,38,22,199,56] 0xb3670b0d700b330b0d70b767330d7079793367b31aeb3367931ae0ce154fc33c9d8749828af930ceb0e02ccc81c191fa07002c6ba2e43c5a58d703790e0dd21c9721d2c243a5c58cd21e2d2ccc960ce0de4c0dc19d2d2602db382386b8000b079708e933cb8380f498470ce08e4b3cbc8725847037,
n 117 4 [686,36,38,22,67] 0x1706e5ce01c9e0dd2605d81c6b88c1b91817331186793231ae0dc966605ccc0bc9867930ced30289f,
n 117 5 [36,48,38,22,689,67] 0xd9c6bc8702ea0e02e3302f260cf2619d260ce05d81c960a03e2c023ff8d1605c33c9867931aec602f3e233302e6605e4c33c98670289f467,
n 117 5 [686,36,48,38,22,56] 0xb8d70243f9359a4c0bb038371ae0a03c0dc0b97386703793233188c0b9988c33c998c460dcd9c6b82c0b99817930cf2619c96d36323,
n 117 6 [36,48,38,22,56,689] 0xf2e05c2c0b82c66166601605f8c35c17c605c35c02dfc33c9ac3805bfc986758701635d6602dfece4c6ba4dd681c0b903bae4c05c1b874df06e000b7f48701635d160cabe2d2c6b92d41e2c0ba2d41d2c0b92c19c1bc981b833a5a4c002c1e5d8c6611c0b8238cd8c0b98d26797016fe93630ce6325a3706e46e4b63037,
n 117 4 [502,36,38,22,67] 0x175074b934b06e9302fd726010de960dd54e701f5f930ce0dd2c1ba5f5a2c0b867930cf2623
]
def nb23 : Array Node := #[
n 117 5 [502,36,48,38,22,56] 0x171ae01b5f2635db3a4c0bf5c9a58d7066fe4b02fc64b0374b898db3aa9ce03ebf2619c021bd2c1bb671aed9c6bf5817eb02e19e4c33c98374b06e9623,
n 117 4 [271,36,136,22,67] 0x5d41c1b8072783749817607d311b4c0b9998c46c635c19c0bf18678b0679323d323d3,
n 117 5 [36,38,136,22,67] 0x5dd9f8c1ba83bb38170370b03700031fc16a0f1605c023fd41c2c05c236f81b8671ae0ce06e00c7f0ceeb0063fc877580487d30d72306e230d7d3037231984702e08e332302e63066fec64716230473e46c6011fe0063f867698269fd323067,
n 117 5 [36,38,136,22,56,67] 0x6b817507017718172583705c58047ff5a2c0b837067b0e19c003bc19c0bf586749e988da66311817333188cc6d323,
n 117 5 [1026,36,48,38,22,56] 0x2e35c036bc33acc19c0bf586706e8b037458370ce0dc003bc8cc62302e66236991e988f4cd9fac0bf581749867b3258378b23632363,
n 117 6 [36,48,38,136,22,56] 0xbbb3f18d771bb38170d70b3670a73e1ae0777cd9c2c35c48701790ea0e1602e19cd9f138d76273670ce35c19dd658790eeb0090e0de4383724384adf90e0cc7c1b8d703750790e02f21d41c1b80b805870487230d7636ce630d7236ce231984702e08e332302e6310abec647e5c4609dbc8d8de5c5870ced308f3fa6460ce243837118359f23d3037,
n 117 4 [804,36,48,22,67] 0x1750702e4be345817d311b4c0b99b4c47a7260ce9302e66930679323d323d3,
n 117 5 [36,48,38,22,67,747] 0x36702e3301750702e14efd26031fe4c19d2605d81c1407c592f8d1605c33c986793698d72302f3e4605ccc4619e4cc62363,
n 117 5 [254,36,48,38,22,67] 0x5d41c0bc9833a4c0bb0392f8d1605c33c98679388d7698174e79369867d38b06c1fa66cfc605f8c0b867930cf271616021fe23,
n 117 4 [1217,48,38,22,67] 0x2ea0e05e4c19c07d7c0bf584021bf8d1605c33c986793d311b4c0bf588da647a623d3,
n 117 4 [566,36,38,22,67] 0x17719b3833a586702fd619d2c46d302e6623699186b81bf5817eb02e9301f7fd323d323,
n 117 5 [36,48,38,22,67,864] 0x6b81750701750702e936ce19c0c0786702fd619c13cfc581bf1a2c0b80fbf8007786fdf11810ffd311b4c0b9988da647a623d3,
n 117 5 [271,36,48,38,22,67] 0xba83817fb6ce9302ec0e06fc68b02f172611b7e4f4c46d302e66236991e988f4c35f8c0bf18170678b0b00c7f23d323d3,
n 117 6 [36,48,38,22,67] 0x90e05dd9c243f1bb3858170d70e07f266ce031fc3386b873df0ce6ce031fe4c35c121c05d21dd60b0170005a83a4380ba43a8382c05c031fc19c2438331f06700c7f498538fd30d7021fe466ce12d7c8c35c087fe99b3824380ba438cc1602e018fe93021ffa60ce0e1bf4d26018fe0ce090e011fe90e0d63c8c487,
n 117 5 [254,36,48,38,22,56] 0xb8d70243f9359a4c0bb03a5a2c968b25c98674b00adf1aed302e9cf26d30ce010de97a66ce021ffc605f8c0b867930cf2606f169623,
n 117 5 [36,48,38,22,67,500] 0x1ae6cf21c0bbac05d41c0ba4db3d980c07f5817eb02e09e7e2c023fc97c68b02e03efe001de46d323d311b4c0b9988da647a623d3
]
def nb24 : Array Node := #[
n 117 5 [271,36,48,38,22,56] 0x2fc60487e020bed9d2605d81c1ba2c0dd160de2c0de4c8cc62302e66236991e988f4c35c031ff8c0bf181706725c583723d323d3,
n 117 6 [36,48,38,22,56,67] 0x48702e1605c16a0e17c601605c17c60be305817930a6df2619ec383380eefc9ac380b018feb306d7f66005817207758000b0243a83c581745a83817160ce487095be0cf1693d30a6ffa647e5c46016ffa6f2e02c087f98c1957b1801605c11c664605c4693d30ced34991833890f162306abe47a68b,
n 117 6 [342,36,48,38,22] 0x580b82dd6000b01705a8380b0182f067090e0dc19c060bd2600b017058cc0580c17a4c1827e98338436fd34980c17833824381ba4392c0121c05c0bece0b0170182f59805b675980c17a4d21c2e2c00c13cc601635cc60609e23,
n 117 5 [859,36,48,38,22,56] 0x331afd9cce4c81d2666c0e968b25a2c9606e9646632354cc8c07d7e4c8d2c460ddb38d76ce35c05faccc19d03c98374b06e96d3,
n 117 6 [36,48,38,22,197,56] 0x586b859b3805f58586b85bb3f586b961c00b1ae40e6ce0002cb0e0058d745c878b4b1ae4b90e9690e06f21c1b84874b8b75a43c5a5bac58740e06f21c1ba59039186bb1b673186b91b67118535f23d3f2ed30515fa646f2e02fac11c191f84723758b0e81da60e13f4c8c81f4c96460dc464bd3037,
n 117 5 [566,36,48,38,22,56] 0x5f8c090fc33acc19c0bf586704fbf04f3e4b02e5ce01c9e19d2c8cc62302e66236991a588f4c6b8060bfac0bf581749d9867037d323d323,
n 117 6 [36,48,38,22,56,500] 0xb0e05c2c0b82dd617d601605f8cd9c17c605cd9c002c161ecdd681c0b903baecc05d2c29a7a5800777d21c05b6745836bf8b4b6ce4b5078b02e8b5074b02e4b62706f6606ec4e96b301ddf23d3797000b7f0166ce002dfc463308e05c11c664602e2c3d9b4c0eefe991acf4c96460dc464bd3037,
n 117 7 [36,48,38,22,56] 0x2c0bbb385f186b85f1bb3858170d7059b3d87b30d70a53f666ce0b0d705baec3a070170a57e81dd60b01705852cf4b90f161ae14bfe2c2987c582c35c16a0f21e2c05e43c5a8382c05d61c19e43837498617f06e0ceb0e930586bf97633671019ec61ae0b367058cfcb8470170a65e11c660b01758749f97d30670a51fa69358706748725f97230370f75e464b487037,
n 118 4 [64,21,316,143,35] 0x4685c05f3e8d0ba97531ee0005e469685dd1c021bc8ded2cf69665d0b80b6f9872301c0f1577b4b7b4b,
n 118 4 [64,21,143,35,94] 0x85c3de8c4630e469618e4b45a58043791bd9570029f1577271570029f237b77b4b,
n 118 4 [64,21,37,35,525] 0x42e3dc000bc61e8c021bc8cf68b25863a59570029f1570471570029fa37b77b4b,
n 118 4 [510,64,21,37,35] 0x28c61d4d2d0bb592c31d2cab8238ab8014fd1bdbbda580be787bd191a588dec8cab99723,
n 118 5 [64,21,37,143,35] 0x46010be0dbfc85c10cf8042f9190bd194b8033fc136f94bd190b81c3a59ae2d0ba2cd69685cf6233872588c70e0067fd1863b8718e960005e55ca5f93a177272972ae42e0033fc00a7c69c0019ff460053e10ebccb9570002f32e7b2ae962ae7b32e4b,
n 118 5 [64,21,37,143,43,35] 0x32d0b8042f91a17cb118d391d1a1752e0005ea378e1ee9685dac967b4b0086f233d863a599742ea5ccb9570024f1970024f197a37b4b7b4b,
n 118 4 [21,143,43,138,94] 0xa60005e55cfbd18abb939570f70017f119970049f35c11caba58639ec96f6f6eceef64b7b,
n 118 5 [21,37,143,43,35,138] 0x85cabb938ab9f70085f119970049e7dc23800bfcd70472ae65e8c000be8cfb8285f3c72ae034de1eef64b3da2d2dedd9ddec967b0c74b
]
def nb25 : Array Node := #[
n 118 5 [49,21,143,43,35,94] 0x42e55de3d18abb939570f7a30109f1870213f35c61caba586392d1696f6eceef64b7ba332e0005e101de0a17ccb826df2ae0053e234b7b4b7b,
n 118 5 [49,21,37,949,43,35] 0xaba1700e9fcb42f9685d35c7ba1752e1eea30f7518f74b42ed64b3d92c45c963dd01c8d0be588c65c4632e231ee0005e96237b,
n 118 5 [49,21,37,43,35,525] 0x85caba6b8ab9f70085f1ee78e30e78e55c069bdec967b4592cf64b0c74b2319704732e0867cab8014fd19970002f4b7b4b7b,
n 118 5 [510,49,21,37,43,35] 0x15742e01d3f4630e78e55c069bd2d0bba3899ec9618e9665c11ccb836ff2ae0053f4665c000bd2ded2dec7de6b9579ae55c3de8cc3a5bda5bd88ccb847,
n 118 6 [49,21,37,143,43,35] 0x55d97c9d0bb93b2cab90b8109f1f70a97e42e09d3c7dc084f90b80aff4d734e55c69d35c2aa78abd194b80093c234794bd1a173c74d7a32aea34d778e2ae070e966b8b42e8b35a5a17258abbdcd73d8aba5a6bbdb877b38725b874b1c380049f4618ee1c63a59e39971f71c38459f1f732e42e1187dc3845df32e55c65dc39971c38000d7cf1c070e4b70e7b70e4b32e7b,
n 118 4 [516,21,37,362,35] 0x1297f2c8e8c61e8ddb9e391a5a2d2c021bc0143d2c31d2c85c1ebfe6b8014f918f70029fa38b4b059cf,
n 118 5 [49,21,37,362,35,94] 0x2172ae9ae2aee4e55c3dd4b81157cd71872ae9618e4b45a5bdb80287a5863a5845bf0029f70e65c057fccb918238014f84701d2f317,
n 118 6 [49,21,37,362,35] 0x34fc9c85c0d39572170345f2970455e61c85c22d79872970455e3dc85c69d35c0069c55cd3a59ac1c3c59ac034e260e1d2c55c1c3a5b6c1c38c76d838732e010be0e1c238042f870e34ee1c8c008abcf1c1c39973c70387259c39ece1c9670e7b,
n 118 5 [64,49,21,37,316,35] 0xa5d0ba9742ea5c61d0b87ba5a176b259ec9618e964685c05f3c033fcd388cc3843af234b11bda9742e02dbe2ae61e6b818ef7b4b7b4b0029f,
n 118 4 [64,524,21,37,35] 0x1ee85d4b8f74b42ed64b1ee80e4685f2c463dc000bd2c4631d4ba170338f01a0f01c0f31701d2f1570029f,
n 118 4 [64,49,21,37,879] 0x1ee30e3dd2cf64b1ee80e4685f2c463dc000bd2c46f655c03a7d4cc3a6b8f77b4b7b4b0029f,
n 118 5 [227,64,49,21,37,35] 0x3dd0ba971ee9685dac963dd01c8d0be588c7b80017a588ded4ba17016df0341f35c7bbda5bda58014f8079f42e1527d0b8c3bda5bda58270f23157,
n 118 4 [64,21,37,345,138] 0x42e02f9e463dd461ee30e3dc021bc8ded2cf64b1ee80ea5c8c03a7cab80aff8f7053df7b4b7b4b,
n 118 5 [64,49,21,37,35,345] 0x10b8f71870f71871ee967b25a2c963dd01c01e7cd388d4b8470f118f70002f4b11bd8aba97e4e03a7cc38f70234f7b4b7b4b015ff,
n 118 4 [64,521,21,37,35] 0x1ee30e3dd2d0bb592c7ba0391a17cb118f70002f4b11c599742e0671e61c7b80e0798b80e979570029f23,
n 118 4 [64,49,21,882,35] 0x3dc61c7ba5a176b258f74072342f96231ee0005e96237b52e85c05b7cab80c778f77b4b07c9f01c0f
]
def nb26 : Array Node := #[
n 118 5 [537,64,49,21,37,35] 0xf71871ee9685dac963dd01c8d0be588c7b80017a588dec0bfff2742e61c7b811a7bda5bda580affa9700cff1ee151bc7bbda5bda5826ff23157,
n 118 4 [64,21,37,138,94] 0x85f2c8c3dd4b8c391a5863a580437919ec31d2caba6b8ab8238aba6b9577b77b4b,
n 118 4 [612,64,21,37,35] 0xf7cb52e3dd2d164b1ee80e55c11c55c7b80e07bdbbda590be59180017a588dec8cab84723,
n 118 5 [64,21,37,35,138] 0x3871ee11afc7bd1919e38219fa31ee23001e7f2c61c13d79871ee02f9ef6233872588c70e003cfe5a2dc3c5a5e592db631c7b863b6d2c3dc003cf80aff8d38001e7f2c057fc23878472af962ae30f35c7ba6b8c39571ee08e7b2ae962ae7b08e4b,
n 118 5 [64,49,21,37,35,94] 0x10b87ba9730e01e7d2c31c968b25863a591b870433e2352e09ebc4661c136f91a588decaba6b8abb938aba6b9577b77b4b0029f,
n 118 6 [64,49,21,37,35] 0x3cf94b80cff30e42e10f3cc394b803cf90b803cf9ac1c3c59ac01e7c85c033fdb60e1c63b6c033fc3dc01e7c0217c1c3843ef0085f0079f21700cff3c7070e1177cf1c0e1c96387231c3919c39ec01e7ca5c2a1ff272170a89fc9ca5c01e7c85c033fc61c2b6fcd70f70a8bf35c61c033fc3dc0e1c9670e7b0e1c01a7,
n 118 5 [49,21,37,316,43,35] 0x19685c0217d4ba1752e85cab8033fd4b8c3a179ae61c063bc3dd2d0bb592cf64b3d92c31d2c8d0b8017f118cb88c65c4632e4696237b,
n 118 5 [49,21,37,43,35,345] 0x10b8ab801e7f938074f8f71870f71870f7518f74b3d92d164b3d92c7ba039182388c11c4608e231ee0005e96237b,
n 118 5 [64,21,37,43,35,138] 0x217011bf34e47967dc05f3c7ba8c3dc61c3dd463dc021bc8cf68b259ec963dd01cd391997001af047cb2ae08e3dcc38f77b4b7b4b,
n 118 5 [222,64,49,21,37,35] 0xf742ea5c7ba5a176b258f74072342f96231ee0005e96237b52e85c05b7c0d07a6b8f77b4b7b4b0029fcb42e010be034def696cee0237e09c3c8cab9c3cd7,
n 118 5 [256,64,49,21,37,35] 0x1ee30e3dd2d0bb592c7ba0391a173ee231ee0005e96237b02ffee4e85cc38f70234f7b4b7b4b1970085fa31ee034def696cee0237e09bfc8cab9c3f27,
n 118 6 [64,49,21,37,43,35] 0xd38455f2170d38079f2171ee52e61d0b8c394b8f742e1ee1163c7b8069c067f8f74b35c5a17459ac0d3a58e1c69dece1c96db18e3dc31db6961ee463ee3870871e3ee4642e034e70e233c71c38461f3c70e1c9646f62325869c00d794b8077f2170a25e52e006bc85c1c3801278c380aff0f70a27e30e0093c3dc387259a73d801a7,
n 118 5 [49,21,37,43,138,94] 0x2173eee1caba6b8abb939570f752e30e0093e6b8c39574b0c73d92dec4cf64b0c74b3ee11c005fc4609ebcab80aff822a78285f0477b4b7b,
n 118 5 [612,49,21,37,43,35] 0x2ae7dc0217c7b9f752e1ee55c063bd2d164b3d92c7ba0399704732e11afcab8014f8471971ee96f696f642e7dd4bf272afc9cab9e3a5bda5bd88c23997,
n 118 5 [49,21,37,1137,43,35] 0x2ae85c03a7f2d0be5a177271ee30e1eea30f7518f74b42ed64b3d92c45c963dd01c8d0be588c11c4608e231ee0005e96237b,
n 118 6 [49,21,37,43,35,138] 0x3872ae34fc9c03bfb938d39570a1fe2aecbe4e7ddc9d9655c7dc7b87adf1ef460093cf1c13a7d18f70024f0006bcfb8c38453f30e3dcfb87ba6bd195751a6b8f71577b70ef670e4b70e963870006bcfba2dc3c5a59f7258abbdcd73d8aba5cd725b6c638f70c76da587b80001af03870871ee1c21f78472ae08ee1c238e1c239e38e1c22cf9e38471ee08e4b70e7b70e4b08e7b
]
def nb27 : Array Node := #[
n 118 4 [49,200,43,273,94] 0xdb18e80e55d35f6c639570050f0f7747258c70035e55e2c1ee7c8c65c8ccb88ccb919570029f08e238b,
n 118 5 [49,37,200,43,35,273] 0x42e18e55c0143cabb93957258c7001af8b7472af16017fe31f6d01f6dac1427b6cabcd7db0f732e23197047119570029f08e2304719723,
n 118 5 [49,21,200,43,35,94] 0x2172ae9ae2aee4e55c3df6c006bc61c00d795730e0469fb631d01c143bc14278c72ae31c0143c964632e23047119570029f08e2304711997,
n 118 4 [834,21,37,43,35] 0x55dac0217e8c61c1137cab80e07a5a2c968b0086fa34072176b230029f2ae461efb646f6234b,
n 118 5 [49,21,37,43,35,835] 0x42e0213e2ae02bfcabb580b6f8f76d8c3b6c61f6d2c31d1631cabc580287ed8c740709ffe2370e4608e23047118cb9199711997,
n 118 5 [808,49,21,37,43,35] 0xaba1700e9fdb1876d8c3ed8c7458c72af1600a1fb631d01c8d0be588c11c4632e4665c4665cd655f93957e4e1efb661c9631e2c8c2391847,
n 118 6 [49,21,37,200,43,35] 0x2aecbe4e85dc9d9655c85c00d79ac284790b82f6f35801af21734e2ae01a7727db297001278373f297db42edb4d700d38ab81c38c7358e1c233f9ac1a715718e9ae00000d7db6070e463ee11d0b8238fb91a1711b872300d38ab84770e11ce1c46e1c8c70e00127ed8cbb8732e0e1ccb918639c3919970c7,
n 118 5 [49,21,37,43,273,94] 0x10bb58d3a6b95752e2af35c3dd4b8c38024f9ae30e55dae2dd1c9655d1735c14ebc1427c5918cb919971199723047118cb9199711997,
n 118 5 [1218,49,21,37,43,35] 0x1576b016df1eed6a5c3dcab80c778c7458c72af1600a1f0618e3dc8c11c4608e231ee0005e65c4665c85dad4b9579ae55e6bb6c971631c8ccb91997,
n 118 6 [49,21,37,43,35,273] 0x69cab803bf80084f80035e6b0d3957358f70fabe3df6c0127b6c17b7ed8f70024f0006bdac61c25579871eed61ee9af4655d469ae3dc55c0000d78069c55e2d35c00427e2db638708cfedb8b0f732ee1ccb9c388dc3918e1c001af6b04770e11c8dac46e1c8c034e55c4678e65c7b8cb9e3838732e468b3872332e8b,
n 118 5 [49,524,21,37,43,35] 0xcb42e010be3dd0ba970f7518f74b42ed64b3d92c7ba039f742e7dd0b9573879af463de8c7ba58c74b18e7dd0b9f742e09c3c2380affd18f7a31ee96f662e23,
n 118 6 [222,49,21,37,43,35] 0x2bfc85c34f35c85c7b94b80093c057f94b8000015fe85d166b034e96f69ae00035f6d8c71ee18edb4b0f7231f708e85c11c7dc8d0b88c22c7918069e6b88cf1ccb8f71973c7230f732e4b237b1192ccb9ec00d7b2c057f90b80aff65801af2170012780034e00aff0006be70e08e00aff0a0de08e00aff,
n 118 5 [516,49,21,37,43,35] 0xab9f70085fa31873c72ae034de968b259ec9618e96094be7dc4655c22df918226fd1918043798b90ba973ef35cabcd72ae1ee61e8c63a58c74b197,
n 118 5 [724,49,21,37,43,35] 0xabb580b6fed8c3b6c61f6c048bdad2dedd9dc05a7f6d2c8c11c4608e23197230086f31721752ed735cabcd72ae1ee61f6c31ccb9199723,
n 118 5 [49,21,37,889,43,35] 0xaba1700e9f65a9742e9ae3dc61c3dc61c3dc61c7ba5a17747133d92c31c963dd01c8c11c4632e23197118f70002f0086f317,
n 118 6 [49,21,37,43,35,94] 0x93c0057fa6b8d3957097be55c003bfb9394b8000035e00049e002bfc61d35c0049e96140fd2c639a70c705ede31d2ce1c001af52e8b0955f1696a5c962aef735cf62ae969ae001279870c706e7e31d2c61c8c282f9199770e32e09d3ccb919c380035ea5c11c229f8472352e230879e4665cab8cb845af08e462ae0012798719708d1e65c8c61ccb92c8dec464b32e7b
]
def nb28 : Array Node := #[
n 118 5 [49,521,21,37,43,35] 0x32d0b8042f8f71870f7518f74b42ed64b3d92c7ba039f742e7dd0b8ab81a2fd18f7a31ee9716971665d0b9f732e09bfccb8014fd18f7a31ee96f662e23,
n 118 6 [256,49,21,37,43,35] 0x77f0000d7a1718700efe61c7b90b802bfc034ee4e966b8b42e8b3581a74b7b72700213e4b6d8c71ee18edb4b0f7231f708e85c11c7dc8d0b88c22af918069f9388cf1ccb8f71973c7230f732e4b237b1192c00d3800015fe01dfd460093c3dc34e0077f00213e70e32e0077f0a05e32e0077f,
n 118 7 [49,21,37,43,35] 0x1af658522fe4e42e69f93b2c006bc85c006bca5c01279872170a47e61ca5c006bc85c29278f74d71a71571a74d70049e3dc55c006bcd669e2c85c2937c59ac006bc85cd3a58ab9a77b4d734ef62ae69d2d35c0093db669c6387b8527f18edb0024f0f7001af1f770e11c85c28578471f7001af2170f03e461403c8c69c55c69c280f84770e462ae0049e78ee1ccb87b87e1f32e78ee1c8c3dc69c96e1c8cf6e1c8c9634e7b,
n 119 4 [410,310,39,23,34] 0x137189ed93b802c789e18981bcfb58ebaa75c029ff6eb100d3f7d7130749fab7d7db3aefaf5,
n 119 5 [51,310,39,23,34,95] 0x18c4d86daee313559c74ee06e7f0c4f0c4d8b8eb98ba339d70228f133ae9dc75d8b8486f7d760f0601a7f060425e6601a7efae15d5,
n 119 6 [51,310,39,23,34] 0x373ecb060fc6cb01b9f3180dcf8e38520f4ee6308f7e9dc71c06e7cc6060edae60ec3005b8ce6305b3ae630c1c5b7b3076d70c1c16cebaac16d8baad83c18099f83070ae0267e060e3330709983b6b98384d838570058f060f0600b1e18396d83d4307,
n 119 4 [63,328,126,23,34] 0x13632c7ab18071f801f7bf3edb19c70098f331333ab0098fac1b19c77d73313334ef500e7f317,
n 119 5 [63,51,39,328,23,34] 0x26c79638ec671d8c4ccc4ccce393bb1e189bf3aaeac601c7e66a8980777adaa9dc240fd4ebb19c71d733133ae62e9dceb80e7f7d7,
n 119 4 [63,412,39,23,34] 0x4d8cb1ead8ce3aac4cf5eac601c7e26ae18053f804c79d70571d7330212f015df02a4f3af57d7,
n 119 4 [63,51,39,23,843] 0x1984e3564eeab133d7ab18071f99aa26014fe0131e75c055fc75ccc4ceba771d7ab7d7,
n 119 5 [674,63,51,39,23,34] 0x13632c7ab6338eab133d7ab18071f99aa26014fe0131e75d8ce38eb99899d702bbe75eadf5c045fb187f1f631333133327705cbf5317,
n 119 4 [63,39,23,320,129] 0x318071fd400fbea266613336b6d564eeab133d738f50157f1d713331300d3fab0263f,
n 119 5 [63,51,39,23,34,320] 0x18ccc26dae71c0013eac9dd564eeab133d7008bf5b54e38376fa99aa26014fe0131e3ae71e338157f133313467ab0263f00d3f,
n 119 4 [63,576,39,23,34] 0x13632c7ab27755899ebd58c038fc4d5e300a7f0098f834677d73313467ab02a4f3aefaf5,
n 119 4 [63,51,849,23,34] 0x4d8cb1eac9dd56667af56300e3f33544c029fc0263ceba338073f998999a7700e7fab02a4f,
n 119 5 [458,63,51,39,23,34] 0x13632c7ab27755899ebd58c038fccd51300a7f0098f038df19d8c4ccc4d19eac098fc034fc71c4ccc4ccc0777d58514fab04e7f51d7
]
def nb29 : Array Node := #[
n 119 4 [63,126,23,34,95] 0x3189b0db5dc626abdb549dea66a89b177d7db834677d7317334eefaf5,
n 119 4 [63,39,23,34,392] 0x31801f7d426e313ab0098f2770098f13c31362efaf58300d3f7d73170577d7db,
n 119 4 [601,63,39,23,34] 0x26c658fb64ee0131e278627060aefae62e0aefafb601c7e66a89aaf6d50af075,
n 119 5 [63,39,126,23,34] 0x9b2f8d8dc6cb1331d404cfc23ff98c123f8099fd4c618389aadae307db1c70077782e7f1c7db630098f61803bbd83b0c0183c18e3c67634671c783637d709b173331709c1b6b800eef7d72d8003bbf6df5c240fc1b170098f,
n 119 4 [63,39,23,129,95] 0x31b5d44d8626007df513559c7277ae189e189b171d7317ac18eb98b82b8eb857,
n 119 4 [632,63,39,23,34] 0x9b8c4eadace3aac4c1477e0c034fdf5cc5c15eac039fcc6d7533544f6d5830af5,
n 119 5 [63,39,23,34,129] 0x60e26a983b6baa3070022fdadc6c1f8c4c038feac1bdfd5edd40163c123fedd5aa0045fb593b82e8f4ef56d6ab61d189a8d8756dae0022fc034fcb60008bf6b00d3f06ede15cebb58eb84d8b9998b84ceb9982b93b9d7ab1d72770aeab,
n 119 5 [63,51,39,23,34,95] 0x18c4d86daee313559c74ee022ff0c4f0c4eac1c123faa71c1747d4cd513aa7705cff562e3ae62e8ce3ae62e75d3b8ebb177d7,
n 119 6 [63,51,39,23,34] 0x45fb2c183f1b2c022fcc60117e38e03bbd3b98c1e47a771c7008bf318183b6b983b0cb6dae0117e0267e0c1c24778099f81838cc60f5183d4c1c2601dde00b1e0c1c2487802c780777aac022fc71c28c7c67318519f8ce38e0117e6303076d730709860e01dde4ee146bcebaac38ff9d727700eef55805b,
n 119 5 [51,41,39,328,23,34] 0xcd8f2c71d8ce3b1899989999c727763c3337e7559d7636b1d7336d7317007779d700e7f83631ae83560ea835506a9d77d7,
n 119 5 [51,41,39,23,34,320] 0xc66613199c70004fab2775593baacccf5c75c0117f19c055fc4ccdb5f6eac0163ea0aea82bd4cd51300a7f4f70207f00d3f,
n 119 5 [63,41,39,126,23,34] 0x66c658f5630d733544f6d8ce3a7b99e189aadad8c04cfc4ccdb5c081fd6ebb6f1c0263e0d8ce3a0ccc4e0d6d06c6e83db7d7,
n 119 5 [63,41,39,23,34,129] 0x18c00fbea137199b5b6ab27755999eb8103fadd5ac6b8071f8999b6bedd5802c7add60da9c15c6b89998982bd5a77ab1d7,
n 119 5 [218,63,51,39,23,34] 0x66c658f56c671d56667af5630d733544c029fd3dcebb19c71d733133ae0577c75eadf5dad8c04cfc4ccdb5c0163c081fc172fd58b9839d7,
n 119 5 [285,63,51,39,23,34] 0xcd8cb1eac9dd56667af5630d733544c029fd3dc0e37a33b1899989a33d58131fa0c04cfc4ccdb5f6eac0163c081fc139fd4eb983c67,
n 119 6 [63,51,41,39,23,34] 0x66cbe36371b2cccc75638e9dd8c9dc71ead8d56c3a33351b0c0b60f37cc62d808bf31860e335b098c1c5b0773eab16c0777aaea3ee3070779e3ee1838cea26a8cc5ba9e38c1c19379e3d55605b183ea71c70389e630b0fe38fa9cc61838cd6c262de3727700a9eab0b15e4ef8dd56307005b
]
def nb30 : Array Node := #[
n 119 4 [41,126,23,129,95] 0x229ee66c3098ce0d561aeac1e3733133313db3ae00b1e75d19c75ccdb5c2b8ebb17,
n 119 5 [41,39,126,23,34,129] 0x18c4c670666e333560da9c2b86b99899989c1eda7bed9f7062be78e678626ab3ae8ce3ae7ddac75ccdb5c2b8eb98b9d70058f,
n 119 5 [51,874,41,39,23,34] 0x19b1963d5b19c755999ebb5b180abf8998b99edd58073fb5b1b5b1e199e199edd5edd58ebc1b18d741ab07541aa8355075,
n 119 5 [51,41,126,23,34,95] 0x3199b0c66e33355edb5393bea733133313db3ae00b1e75d19c75ccdb5d3b8ebb17db834f7052df062be8313338354173f9d77d7,
n 119 5 [51,41,39,23,34,392] 0xc6263309b8cceacf1c9dcf1ccf0c4d8b8eb98b9f76b1d7336d7db3ae00b1f54182ba0c4cce0f6e0d3dc123f9d77d7,
n 119 5 [601,51,41,39,23,34] 0xcd8cb1f6c9dcf1ccf0c4ceba338eb99b6bed9d70058f83057418999c1edc1a7b847ff3aefae3ee66266626abdb4ee75d8b9d762eac1857,
n 119 6 [51,41,39,126,23,34] 0xcd97c6c6e3659998f538fb857cf318308f1f7d4e630c1c26c1c66307db1c731b846ff1c7db633c76198dd83b0c01839d735c6763467359d7631d709b1733317099d719b172d9d700a9e3ae5b62e1e3fcc5db675de38ebb6d8b9e3c18fb8c1c192f8fbc1b1a0c66c1c26c1c67061300c6e060e0c9bd838490f833ae8360f06307,
n 119 5 [51,856,41,39,23,34] 0x33632c7ab27755999eb9d7636b1d73173afb75601cfed6c6d6c7c667c667b757b7568cf5630d733544c029ff6d53aefaf060af5,
n 119 5 [51,41,39,23,129,95] 0xc67dd8399b0c263313559c7277c6f86678666d63ae62e8ce3ae66dae9dc75d8b9f70ae1ae8333133313028cf062be15c17479d700d3f,
n 119 5 [632,51,41,39,23,34] 0x66e333ab3ee71d56667ae75cfbb58eb99b6bb17ab00e7f8305741899982ba0eac1bdf9d77d7319f738e6626662678f19cebc673aea85783,
n 119 6 [51,41,39,23,34,129] 0x18389b071330719b07331838d4e7ddc6c1f8ccc7deac3d17d5ede373c70611fb756c6e3539f72770733e9deacfbaad874666a361d58cceb96e3381c4f4672d9d70af7e3ae6b8ce7dd19cd675cfb8eb84d8b9998b84ceb8cd8bb6cebd58ebb6d8baac035380c1c66c1c26c1c6615c4c15cf1c60e0c97cf1c2baac1de7b07091de15ceb82bb070ae307,
n 119 5 [51,412,41,39,23,34] 0x66c658f56c671d56667ae75d8dac75ccdb5f6eac0163cfbb19f76333c333c3dbabdbab62e5b3ae7dd8cfbb199898abedd5edd582e5f3ae01a7e83,
n 119 6 [218,51,41,39,23,34] 0x66cbe36371b2cccc75638e63700a9e38f56c6ab61d199a8d87563300153cc62d9d7631d709ad8cd6c2675c660000153d8c15c7de0d8d0633a89aa338309d4f1e0ead0678f5ab541dcfd405b1d7d4e6b00a9e6300a9e6bd4e6316c00a9eb61302d80c6e60e0ae0054f0b43e0ae0054f,
n 119 5 [51,576,41,39,23,34] 0xcd8cb1eac9dd56667aed6c60267e2666dafb75600b1e7dd8cfbb199f199f1edd5edd58eb806e7d8cfba0c4cce0f6d075609cfe0df5d5,
n 119 6 [285,51,41,39,23,34] 0x19b2f8d8dc6cb0353b193b81c4f4ef56c6ab61d199a8d8600b66a78ce135b198002678002a78b719d57063ee15d8c15c7de0d8d0633a89aa338309d4f1e0ead0678f5ab541e6fd405b467002d8cc00133c00153c0e27b6f1baac353983a0c0389e167fd06c1d5,
n 119 4 [51,41,270,95,194] 0x30e8cf5c67878dd5658e75cc5cebb171d7a3e31d78cf06ac1d50750ae83e3a9d77d7
]
def nb31 : Array Node := #[
n 119 5 [51,41,23,270,34,95] 0xc6aba36a7277d4f47867af8671c18bfe18cd8b8eb98ba339d74ee3ae8ce62e75ea835415e0c2ba0c15d583a9d77d7,
n 119 5 [51,41,39,270,34,194] 0x6319e1b53f1963e1d19eb82cf78317fa3559d73171d74673afc63ae8ce3af4706aa0c15e0c2ba0c15d06a9d77d7,
n 119 4 [872,41,39,23,34] 0x336b2c7a327700a7f333d73af96d63ae66dae02d3e00b1f060ae83560ead0757d73af5,
n 119 5 [51,41,39,23,34,1053] 0x18ccd8671cb1ead464ef4787467aeb63ae0153ceba338eb98b9d74ee3af461677d06c1e0c15d06ac1d506a9d77d7,
n 119 5 [762,51,41,39,23,34] 0x30dc787464ef4787467ae75d8dac75cc5ceba771d7a383631ae83560ea8354ebbeb8e38cf0f8d57469dcebc673af19e0c2bc1857,
n 119 6 [51,41,39,23,270,34] 0x1a9c71c2cbf98c15678e3ea731e1b2c60e0d9fd9786630637a31c731b8392f1c7a3318030706373ae6b8cec68ce6b3ae6316cebad8eb80267c675b4676196cc5d8630718dd462db1751c18fb857630571f7833185760e15cc1d06c1e0c183c1d58660f583618c6f468360f075a35583d405b1d7,
n 119 5 [410,51,41,39,23,34] 0x66e333db2773c733c3133ae7ddac75ccdb5f6ceb802c781bcf9f7a801f78ab8053fedaa75c24379d7319c73ef86678666ab4efb675d8b9d762e83,
n 119 5 [51,916,41,39,23,34] 0xcd8cb1eac9dd56667ae71d8c055fc08a3db5d3bd58073f9ace3b1e199e199b6d3bd58ebc1b18d741ab07541aa8355075,
n 119 5 [51,41,39,23,95,194] 0xc671d6c6797c658e71c9df1baac1537c18bff19d73173aec5c75f2ceb98b9d74ee3aec5e0d583aa0eb06ac1d506a9d77d7,
n 119 5 [1202,51,41,39,23,34] 0xcce3e599d193bd199751999d74671d7336d74ee3af47060ae83560ea8354ebbeb98ce3e5b0d569de8cebb173aec5e0eb075,
n 119 6 [51,41,39,23,34,95] 0xc6e66164bccf0d6d860ab3f0cccc1c6a738ee30839fc600353831ba776198dc1c97b0d3b8cc002a78eb96d8b8594f62e00713d19c71da9c75c26c5cccc5c2675c6600153c75c9dcc6f50b2df58360e830611f0753071a9ce382b8399f0af0671d0633a89aa3383098c6e9dd0611bfe0ea9dd50791f5833ae8308f7f0751d7,
n 119 5 [962,51,41,39,23,34] 0x30ce396383cff9c7ab197c3ab3ae8ce3ae62e75f6eac039fe0c15d06ac1d506a9d77d731e59c719f1e1a8d8b9d762e75eb07583,
n 119 6 [51,41,39,23,34,194] 0x183800d4e060f561647eae8f1ba8c1567d1d5b1b8d4f964ee1073d3bd5b2c307e3518367fa302db175b62e00099e353b2c5b3af963aee32db170004cf62edb3af563aedb62eab8360f0660eab07a8c1c6a7cb05760e15c183c1d5c660f58371d4f1e0ead0678f5ab5583d405b1d7,
n 119 7 [51,41,39,23,34] 0xd4ecb5be331850bfe365b5398da9c71f1ba7731855bf4ee38ed4e6330761e37a3198551fa36196c66d4e6b0f99f19cc6b719cd6d4e6330709adb1719adb17099838cd8ddb61577cebaad6cebb6d8dd56d4e3eec1c2b98c2b078571f76a73196c66c1ea1360f51996c26c6e78ec1e0d56158be0cf1d8dd5615c3ea1643ea5b1d72d8745f8360f51d7,
n 120 4 [113,55,185,42,82] 0x757027ef2ce0207eb6eb5cdba8c6dd766deec6deecb3aa054feab3a81aab3a336f5,
n 120 4 [113,55,45,42,626] 0x2f7f64e0015eb6ea6b5c6de0b9b75d8dba8cdb81aa21ea9bacdaa9ba336f5
]
def nb32 : Array Node := #[
n 120 4 [322,113,55,45,42] 0x23adbfd9b75d8dba8cdbd53759b5537466deaeae04fde59d6b811b79b7bb030103f9b,
n 120 5 [113,55,45,185,42] 0x16bbab841af7d8258f7575aefb2cecb0f382adf65967757054736e00f76a6bb00736eeaf760207e6de0b8db8081fdda0b83ce59d4751e8cdb80057d5d5ecc03acdd5ea00f660207f510ea8081fd9887598005780a9faa0015e1e7151d4751c6deaa3,
n 120 4 [113,55,45,167,82] 0xbdfd4d6b80057e5adbad736ea336f4636f466dd466dd4ce6054fc0d36e736734dd19b773,
n 120 4 [623,113,55,45,42] 0x32d4f2d4cdbaec6de8c1cfbea9ba801f7803979b7a336f502f7f53cb000af0236f36f46060207f5,
n 120 5 [113,55,45,42,167] 0x2a3b27081dec9cb3ad7000af04b1e59d938081f810ea6b6e0b3bedb967757a30103f36f05c6dc040fe8d05c087535dd47bb36ea636e76f4659d4676e6dc002bc00010e02a7e9b757043cd80057b9bb73980057cd9db8a8ea3a8e36ee6a3,
n 120 4 [914,53,55,45,42] 0x32d6dd4cdbaec6de8c0037c85d4c0c00fbcb3818f701d1b9acdcecce6b336f466dd5,
n 120 5 [53,113,55,45,42,82] 0xeae0015f976dc439b7518dbaec6dd466dc13579cc0a9fb9acdcecce6b3a336ee6b5ea38258f0103fcb059de0207f6dc156fad70236f36f4603,
n 120 6 [53,113,55,45,42] 0x10ecb3cf6ddd5c210fdb765843bab8438038547bb0070877571e73b70a8f4676e3ce0015e10eeae0054fecdd5c21c01c79c002bc00a9fb9800578f39db82a3a8d51c6dd05d4610eeae151c2107bab843bec79c002bc2a38433f000af1e73274171b754751aa38dba0ba8c0087,
n 120 4 [62,55,185,167,82] 0x59ea0225e64e6ce03a8872b5195d18aeb762b9bd8e59c002bdcd675b339cd8972b1b7,
n 120 5 [62,55,45,185,42,167] 0x3ec0750879b367a9670112f2cea60b33cb3993d18aea56bb2bbb15cd95a8cadcd667353757b339accb3800578972b1b7,
n 120 5 [53,62,55,185,42,82] 0x14cc9cb3843adb8872b518ad7657762bbb005de59c002bdcd66e7667359958db967a8089780be782ccfa80cae8cad573055bf5,
n 120 4 [881,53,62,45,42] 0x1675b72cee6a6eaf6659c002bc7ba6c3dd51ee0347e046de026dea656001be59c5612e575158f7,
n 120 5 [53,62,55,45,42,626] 0x7db271675b72ce14cfc5705cad762b51958194f398877353757b32ce0015e25cac6dc0d54dd4b3d4044bcae8cad57304b1f5,
n 120 5 [322,53,62,55,45,42] 0xb3adb9672b5d8ad4656e6b373b32ce0015e25cac6dea9ba967a8089795d195aae6106bea533272cf6dcaeecaeedcecdcecc0759b,
n 120 6 [53,62,55,45,185,42] 0x87298579f7d8300f298877d96765879c2117b2cb394c151cac01eed4d7600e5653bba8f765705c5751caeed05c1e72cea3a8f46562cee6fbb35359bedcca76679ecdcc439ccf3b9d98875980177b99673980177d98b3b984b809c7ea384bb98aea532a38428f29d5f60079c0a8e2ba8ea3a8e2baa8c0271f399e7a8e10cfea73,
n 120 5 [53,62,55,45,167,82] 0xfb533ce2cf96b6e79cad4657462ba32b5195ec7737577359b9d99cd665636ea7366ce030540f0599e9ba32b4db982cef73
]
def nb33 : Array Node := #[
n 120 5 [623,53,62,55,45,42] 0xcb53cb532b5d8ae8c0037dcd4dd5c1dc01cbc4b958dbd53753355374656ab9840efabed4f2c59cae8cae8ecdcecdcc07375,
n 120 6 [53,62,55,45,42,167] 0xa8ec9c2bc7b272ce79c59c180796764e3ce043a9adb8336fb6e59ca74751e8cae0b8aea395d1a0b810ea6bba8f7656a62b3b7a32cea33b72b1677310ee610eb310f66043b63d9a9acdb1dcca76664ee659ce664f662cee612e035dfa8e12e0004382a3cd8b3951c21478b3cdb274d8aea3a8ea38ae6d4601aef9cc43d470841f3673,
n 120 4 [53,112,169,42,82] 0xa62ceedc6dd6dcdbbb739c177359b98acdbd981aa034d819b701a6c075,
n 120 4 [53,112,45,42,618] 0xa659c0037d6dc038acdb8877359b9dd9ceccdb80ea381a6c06a81d4075,
n 120 4 [355,53,112,45,42] 0x11d6dd4dcd4dd5eece766069b01aa07501d404dbc59ddb9b72b1b7b3031b79b,
n 120 5 [53,112,45,169,42] 0xdb80f9783ebf298217f01f2f36e5376ecb0f382ddf65bb729820bb9beecd4d66fb7329d98dbb9887398dbd9887598006fa0b9cc0037c3ce06539bfb4d94c0df73636ea8e031b72a383ceedd5a8f503000df105dcc0751c0ea73,
n 120 4 [53,112,45,182,82] 0x29b2cdb8b3e5adb9b700e7382e2b36ee77673b303540cdb80ea06a81d4075,
n 120 4 [491,53,112,45,42] 0x59c03e59677359b983b8005781a6c06a81d40752980736e001be5636ee60636f5,
n 120 5 [53,112,45,42,182] 0x20b96707cfe59ddb9b70072f042feedcb38db810e01d6dc169fdb7000008741759809b7821eccc9dccb39ccc9ecc59ea36ea8e031b72a3810e01d3751e6c0c0380c59eac9d516703327105dcc0751c0ea73,
n 120 4 [842,53,55,45,42] 0xeeb6e1dcdbe58071b70ee001be069b01aa063dc0757359b9d99cc3ba8ea07503,
n 120 5 [53,55,112,45,42,82] 0x14c59f2edb887057de7382ee6b373b339d99b782e085fc6df2c169f8dbdb705bbe6dc5606a80d3603540ea0354075,
n 120 6 [53,55,112,45,42] 0x10ecb3cf6dca60d0bedbb2c21ca610efb082f66fb087298f39938417733271e716708701f2f082e0fb7c07cbc21ca63ce00e5e105c1f27803978f38b38004394c2a3cd94c21df63ce2ce151ea2ce3ce64e082e73417a8e06020b951c0d05c6dc417,
n 120 4 [53,62,169,182,82] 0x53000df1670136f15d18870083ee600e5ee6b373b339dd81aa07501d66c069b2d703,
n 120 5 [53,62,45,169,42,182] 0x298ae8c21eec04dbe8ddb8006fbb700e0b03c038b3b9acce6b373b339acdcc01cbea0355360736034daa032d703,
n 120 5 [53,62,55,169,42,82] 0x298b3bb70875b710eede8c0037c15c7c1607d18ac020fb980397b9acdcecce6b3a305bbee606a80d360736034d80d52d703,
n 120 4 [753,62,55,45,42] 0x335b7331eebb0f733000df7342eeae0ae9e0015e0347e36e069b01aa075018f7032d703
]
def nb34 : Array Node := #[
n 120 5 [53,62,55,45,42,618] 0x14cb39dbadb8072b51aee8eee8c0037c0ca79cc43b9acdcecdcc01cbdce8c10bfb9856ff01d47034d80d503a80d52d703,
n 120 5 [355,53,62,55,45,42] 0x23adba9d1aee8eee8c0037dcd4dd5ecdcc01cbdce8c1f5fb981a6c06a81d406a96b818038b3bb7b6e2ba3bb73b373b3039b039b,
n 120 6 [53,62,55,45,169,42] 0x43803856ef2982bcf00710e5376ecb0f383c6f65bb729820bd1803905c2047803d194c00f3820bb9beecd4d66fb7329d99e7b37310e733cee76621d660083ee6edce60083f6676ee679dcc07cde82e0f93dcd4606539bfb4d94c0df73751e6d51c0751c0ca8e0f3bb756a3d40cedc41751aa381d54601f37b996bd475ae0673,
n 120 5 [53,62,55,45,182,82] 0x5300e79c59f2d6dcf3807bb0136f1583cb782c0fbb01cdee603e5ee6b373b339aceec169fb981aa07501d40d503a80d52d703,
n 120 5 [491,53,62,55,45,42] 0x2ce01f2cb3d1aee8ccba8cb3b9acdcc1dc002bdce8c1f3fb981a6c06a81d406a96b8194c03e59db8aeee8ecdcecdcc0ea075,
n 120 6 [53,62,55,45,42,182] 0x82e59c2b6796776e79cedc15e7bb72ce3ce0438075b706f1f6dc000870417bb3b720b8408f3b7bb1677310ee610eb310f6604380737d98075980737b9803d9993b996739993d98b3b98877302027a0b83edf735dd6a3d551c0751c0ca8e0438074dd479b0300e03167ab275459c0cc9c4175daa381d57602027b996bd475ae0673,
n 120 5 [711,53,62,55,45,42] 0x59d6dcb395aec56a32b7353757b32ce0015e25cac6dc85d4c0c00fbcb3818f701d18196b81bef2d4cc9edb967a32ba32b7304d5ee621d5,
n 120 3 [1173,53,45,42] 0x65adb94d361eea8f736ebb1b7399b7a8db8f7,
n 120 4 [53,714,55,45,42] 0x32d6dd4cdbaec6de8c0037dcd66e766730ee6dc2b4f9b773aa6eb36a87736f466dea03,
n 120 3 [720,55,45,42] 0x66b6e663dd761eea31ee069b01aa075018f7,
n 120 4 [53,55,1190,45,42] 0x775b70eee6b373b339877a35dd1dda8c3b8db81a6c06a818568f01b9d4075,
n 120 5 [548,53,55,45,42] 0xeecbb6ff6b6ecb0ee020be6dc039beef2d7601cde6df2c6dc0107e8c3ba8c0107cdb83b81b63cde5a6db1c0f2c06005df50eea801778183bd46dc0e8c0636f551b9b2ecfed66cb730105fb35b7730ee735b7b3077735182bef1b70e57ea37336e7354135780c3b47aae603,
n 120 5 [548,53,55,45,42,82] 0x82f83be5db710e6dd4636ebb1b7519b70354069b01aa063dc075043acdcecce6b336f466dea07503,
n 120 5 [716,53,62,55,45,42] 0x32d6dc0380d2f8072b19776e56e6b373b3730072f12e5636e069b01aa063dc06a96b8194f2c038b3db776ea373057dee621ea07503,
n 120 6 [53,62,55,45,42,82] 0xf380010e03ce5612d3cae8e0ba8c15e7d195a0b810f96bb06f1f7656cb079edba8c1e37d195adb8700f10e1327c21ce621dcc043b9d9b2c21ecdcd976621ecdcedb9cc43b9d9adbb984b80ff3c1a1784bb98ac0c25f781d6a3aa0c03ea06a8e043e5a6c19b7cd81b2c1e7b6ea8422fa81adbd45607460315d54601fe7b996b8421f5ae0673,
n 120 7 [53,62,55,45,42] 0x10ecb3cf6dca61eafedbb2c21ca610e00f05eeca613bbeec01c21ca63ce76f05e8c59c274fd19db8f38b3887737d80126fb37d80126fb33270024dee664e0049bdcc25c00937854ff0970049bc21ca751e6df612e3e6ca610efb1e7167a8f53270985f51671e732741715d470351d470315a0ba8c0049bce6054fd6b84b3f5ae10e73
]
def nb35 : Array Node := #[
n 121 4 [177,54,104,44,81] 0x333ba4e4748c3a46c5e9481c50da487d008af04750e3b4847010df2847,
n 121 4 [177,54,60,81,179] 0x13d1d768c3a4739bd286d2362f4ad0010f1da41390c0be3c0dffdb1609e9e58b,
n 121 5 [52,177,54,60,44,81] 0xcce1ce6f5a30ed1b17a520715a0021e43e8138238139876823a072847ea475d2cdc170f92d0585e4946d23b,
n 121 4 [47,54,104,44,621] 0xedbe7648274a2d2a1c584e520714369437411fa97411c6cbd,
n 121 4 [617,47,54,104,44] 0x128b49481c50da7a08fd4ba08e365e99b8ed316021be540e43e847,
n 121 5 [47,177,54,104,44] 0x90030f30ecdc61c00c3d266e50005f40ecdc81c0017ca66e323a436002fc6ca4a87337090be000be08b7ccdd438005f0272543987008af24139874271543a07008af1613903f4cdc003be0b0bccdfa0061e323987749323f45000ef800bf17a1b0647,
n 121 5 [47,177,54,60,44,179] 0x66ed18734c380187943629038ad0010f1da409e2c0be3da61da8b40e58b4f475c166fc170fba1cee8d97a43,
n 121 4 [943,47,52,60,44] 0x69870030f4a2c968086ff411dd0e7ea5d432903940043da2937497a87d43,
n 121 5 [47,52,54,60,44,621] 0x5f028ff3413b4c38018784d5f16139481c56800879d928b25a08b7c928da50dd0477439dd1b2f53d1d7,
n 121 5 [617,47,52,54,60,44] 0x6987006af29038ad0010f4a2c968485f24a369e823ba1cee8d97a9e8eb99bb4c3b4c3950395038ed31643e847,
n 121 6 [47,52,177,54,60,44] 0xd0134f30ecdc61c04d3da66e50005f40ecdc81c0017ca66e323b5e6002ffcca68273370acde000be0a1bccdc138002f8c8e30f91cd04e30e0005f903800bf1613903a599cc8e0cffd99c323a7239ac8e0f0fd2d24366470017e1b48a0003bfd337000ef845ff337ee6774d1ce61c39cde8c380017e1b0017e2f43600c8e0a3ffa647,
n 121 4 [52,173,101,44,81] 0x667218b09ca30e5750c0043c11fcc36508e764a1a51648ed164847,
n 121 4 [52,173,60,81,176] 0x2a180e2fb461ca0113cd430d9413ba0511e06e3ed08e91da4ec9434943a2c98b,
n 121 5 [52,54,173,60,44,81] 0x6670044f350da30ed750c09c11c09cc3b423a1940717cacdc153f8ad0563e50d9d92869459250e8b2423a4769,
n 121 4 [47,52,101,44,675] 0x3338d8a09ca40e5f32723a51648ed3d21823a1948608e76943,
n 121 4 [581,47,52,101,44] 0x530e0061e945923b4a1823a1948608e769433370d94c38086fa62dd43f3
]
def nb36 : Array Node := #[
n 121 5 [47,52,173,101,44] 0x5006af30ecdc61c01abca66fe666e1263d99c10d799bf9e6702717ccc3800878a09c61d2ccf16cdd16cce9337109ca3b0017e7692a2c0043d391c90010f8b64743337000ef82b1f33743667109cc390c50109c86480077c005f92863b,
n 121 5 [47,52,173,60,44,176] 0xcdda30e6987006af0d9409d0381447b4c3b4c3a4764a2c928745931654301c5f0595f054fe430044f4375276943,
n 121 4 [695,47,54,60,44] 0x1bc60061e520715a021bfd0477439dd21f528b480457b4926e54a193d,
n 121 5 [47,52,54,60,44,675] 0x667028ff3413b4c3803578d8a40e2b410d79427079391d28b24a1c91da7a430472180227a1950c0717d276943,
n 121 5 [581,47,52,54,60,44] 0x69870030f29038ad0931e54a2c928724769430472180227a1950c0717d276943337698769870d9503a62d316ea1847,
n 121 6 [47,52,54,173,60,44] 0xd0134f30ecdc61c04d3da66e09ccdc26dfb33827bf33704ecce2138c3c2734138c3940017c84e0d13c0017c21396139a84e0cf7c0000efa599e2d9ba2d99d266e213b4a1c005fa874b516002fe2d391c90017e98b647109c5000bf3b48a8666e001df0919e66e8799c8668044f30e0089e680084e0003be86480077c005f92863b,
n 121 4 [47,54,104,81,179] 0xcdd43b3728745b7339b91ca1b28d8a3650d959b823a87740dffda08e3651b,
n 121 4 [910,47,52,54,44] 0x1481cae3cce764dc765e823ba36555ba76d187346ca364a19bd,
n 121 5 [47,52,54,104,44,81] 0x61e0a8bcdc8ed18768d8a1b2071436550f91c116f80457b3705ddea1c91b28d95d66e11c13b4c3b411c6ca08ea1c1617847,
n 121 5 [47,52,54,60,81,179] 0x337667c8ed18768204f680187943651b1436d0010f2733c5817c7c5b41777b46ca36566e08e0077dd698768238d946c136bc170f847,
n 121 5 [1055,47,52,54,60,44] 0x69870030f29038ad0010f71e671db4022bc9b8ecbd0477439dd1b2f45bba76cdf33b37cced0545ed04e51b28d924308fd,
n 121 4 [47,52,101,81,176] 0x66fe6cdfcc5f368005f3613a47693b24ed23b4b37047f3740dc7da08e7693b,
n 121 4 [1168,47,52,54,44] 0x99c002f8da51648ed28608eab218da4ed286d18768a93b49df4d43,
n 121 5 [47,52,54,101,44,81] 0x6670617e6c2768c3b7ce13821af0010f66e0c37fcc53b24768b247648ed2eb3708e09da61da08fe60ac7fcd27693b,
n 121 5 [47,52,54,60,81,176] 0x199d9bc2768c3b40fc7b401abc5000be81c0a23d03b4186fb523b49d923b2872476966e08e0077dd698768470541f054fe08e7693b,
n 121 5 [702,47,52,54,60,44] 0x6987006af267000be1b680087a5164943923b4a182390c0113c11c863693b4a1b33b37000bed0617ed04e2a4ed276e84743
]
def nb37 : Array Node := #[
n 121 3 [703,47,52,44] 0x128b4f411fa9750ca30e2937497a87d43,
n 121 4 [47,52,1028,54,44] 0x1481cad18734267f95a9459251b48efa08ee8d97a86eaaddab,
n 121 3 [1159,47,54,44] 0x1481cbd0477487d4a2c926e54a193d,
n 121 4 [47,52,54,758,44] 0x3461da5207286d28b484ccf25a91da50c11d0fa435590d5676943,
n 121 5 [422,47,52,54,44] 0xa03f1e81d4b90380fc794cdd20409f16a5d160409e952e486ceca3b0da45ab33708ea5c11ccdead4baac50089e360089e2d58daac91ce761ce4d58eda66e61d4b8c399bb54b9a2830bf0d84fcf15a366920a8bc761c27c969d8c3823b6acd04730eab,
n 121 5 [422,47,52,54,44,81] 0x585f1b143640e53b24768b2476955b3708e09ca3651b49da4ec04e30e68d946d27693b08e6987,
n 121 6 [47,52,54,60,44,81] 0xef8753f04e13d7c09cd04ed004ed30e66e04e61da66e3613dbc6cb09c504f7e51b427009d9b9038463f40e00276bcc21cff994d3b09c7e769c8e48286f49db23804ecdd160d8be2c004ed28706e9ea1d2d24367651d86d2280027000ef8009c61c139a11cc38238a001df0919e28471b04724003be117fc908e3b,
n 121 4 [457,47,54,104,44] 0x2516929038a1b4810afb37433a74a1948636a1d9be6750e760115e91b28d95d,
n 121 5 [47,54,104,44,179] 0x3238000013b23a2c00c3c04e5008af1b84e1b008af2a13804f99c81c005fa072801878c8ed0d800bf1b29a8610f7d0faa1dd045bfd43008af009f3382382eef08fdcce4337b16e9a868be8a86364317a1b,
n 121 6 [47,52,54,104,44] 0x4e0061e191cc38018781399b8138002f8000bf40e000be04e66e0c8e6b23800bf1b84e53409c00c3c3238474f0030f027337004270d864750e1b4271409ccdc00ef8470030f06e9e11ccdc09c00c3c191c61d91cd191c0002fc360017e2a1386c191c022bd91c1e1ff4647,
n 121 5 [457,47,52,54,60,44] 0x1a61c00c3ca40e2b40043d28b25a10f7c928da40857d9b90d56865218d9d3a50f33b37ccecdcc3b4c3b46ca3651dc5a5d,
n 121 6 [47,52,54,60,44,179] 0x323b413b409c61c13987009c0813cc3e671870204f6b3394005f946e1386c005f8d9509c027cce40e002fd039599c04a9f6bcc005ff980004e0c8e0254f9ac8e11d3e2da8b0d991c005f86e2c54309e7e87d003bee8286fea1800ef804f99c11c1b17847ee6774dab30eab37a61dd150c6c862f436323c5ba0cfffa868b,
n 121 4 [382,47,52,101,44] 0x1481ca945923b4810afb37e80b9f97a974efcd9b8005ff31b0010f29da4ed243,
n 121 5 [47,52,101,44,176] 0x2138000013a1390380357809d20021e7791c760021e9647009c002fa2c005fc5a401abc42768ec005f9da4de8472fea1f990c10d7a1f40043c027000be08e0c37c23f4002fba6a1987219bd2074327a76e92863b,
n 121 6 [47,52,54,101,44] 0x9c01abc213987006af027337027006af084e11abc01abc09ccdc0009d99c0005fc5b3381399b82139a84e002fcec0109f239da1380087884e04e66e0077c23b338439f08e66e04ecce084e30e84e68021380087a13833df4300000bf1d8005f92c8e3b,
n 121 5 [382,47,52,54,60,44] 0x1a61c01abca40e2b423979528b24a1c91da40857d9bbaabe80b9f97a974ed99c002fb3730ed30ed0da0729da4ed243
]
def nb38 : Array Node := #[
n 121 6 [47,52,54,60,44,176] 0x427682768138c382730e01380fc7987000be30e03f1ed0005f0004e084e0232f9a84e11abd039a90017e93bc8e3b0017e769647009c002fa2c005fc5a40017c0465f6943800bf50e0427207000bf3b4903f4275ff50c00ef90c13dfa1f40077c027000be08e118fc23f4002fba6d5987559a042740e430689e87d2074327a76e92863b,
n 121 7 [47,52,54,60,44] 0x9da0269e0051bcc3809a78028de04e000bf09d0399b84b0f40e000be04e66e0028de680a3784b6ff30051bc09d99f23c599b84b7f8b66702733700146f3723a870991ea1c09cd4270de473b14005f9d86d09c5027337003be11d99c26378473370276670273400efd58c3801dfab3409c61d09c5003be861b0f11e862a1386d91c9003bfd1d851ffe92c8e3b,
n 122 4 [876,119,120,128,118] 0x4b76c6dda9ee9693a7e9b70504f4ba4311f4a6dda29da454997a87d43,
n 122 5 [119,120,128,1246,139,118] 0x2b4db9a56d2b2870cf2800ff4b76c928da47656d4f7932c980d060349d3f4adae8d97a434f4ebf447d,
n 122 5 [755,119,120,128,139,118] 0xad1b73b6a038d8eca56d4f7932a2b8373b6b7e95b5d1b2f45bf4efa23eb4ada5651b28da409c160643,
n 122 4 [1147,119,120,139,118] 0x579a03b53de4ca8afd2b6ba437447d495b491d924b4a193d,
n 122 5 [119,120,128,139,1112,118] 0xd2b69595a25ca1b4b501c38979200ebd23b495b53dc0cb5c0654574b49d3a195b50dd2a181c5f49da486d343,
n 122 5 [742,119,120,128,139,118] 0x1b68dba5bb648ed256d4f70ce36bce9693a7432b6a1d27431b49da486d343695b4ac549da4ec1382c0dd,
n 122 5 [119,120,128,139,756,118] 0x36dbb6d1b6800878a76ddb3b246cec007f95b53dc0d06031b5e706e76d6fd55f6add5590fa86e90c47d,
n 122 6 [119,120,128,139,118] 0x139a04e12e0004e6813b6c027000ff0d803af3b1426279d86c003fc5027158139a02703027341381a4c013ad7498027032580278325800138ac09cd009c003fc50f13e861b098fe8628007f86c00ebc9097ffd1d84c1fe920075e3b009c001603,
n 123 4 [757,135,114,109,115] 0x4840503d75c55d2d274fd080cd7a5d2188faa4e6629da454997a87d43,
n 123 5 [135,114,109,575,142,115] 0xa731984cc250979e56ee908b724a3691daeb8abc9964d955949d3f4266e8d97a434f58bf447d,
n 123 5 [1100,135,114,109,142,115] 0x50a93a422dc928da575c55e4ca8ae9693a7430a7394863600b3d24369a189844c23651b29d81380967e5d,
n 123 5 [135,114,109,142,356,115] 0xcc266128549c369085bbd927b1da575c55f2ab254574b49d3a184cd0dd2a1b7749da486d343,
n 123 4 [744,114,109,142,115] 0xa1019af4844c91da575c55e4ca8ae9693a7e844dd21f50dd4f447d,
n 123 5 [135,114,109,142,565,115] 0x9844c2361eb1b14ec2267648d9d80cdf5d7157c853b236bce0dcedadfa14e70bf3ee803dfe90fa86e90c47d
]
def nb39 : Array Node := #[
n 123 5 [760,135,114,109,142,115] 0x50a939d844cec01b79d9575c55e4ca8ae0dcedadfa1337487d43748623e89844c21b481380967e7a87d43,
n 123 6 [135,114,109,142,115] 0x138204eeb000270409c260139bb86c304f9d8a1823cec366ee281382027c809f20272ae09f293004e29d26009f24b009c05800138204e33009cddc5007be861b0c0fe8629bb86c3037a19200f7fa3b0c0bfd2401efa18ec009d902754027,
n 124 5 [149,158,155,153,156,160] 0x3427ae908b725a80e113089b595dbba5ed2f61544cada9ee9693a7019184cc4656d23488dedda91817,
n 124 5 [149,158,153,156,160,770] 0x12b3456667afa9c910e93316e4b501c0d901b2060339e9ee9693a774cccbce7695b4ad2f662f503017,
n 124 5 [149,158,153,1031,156,160] 0x35460800d7800ff2b695b52c2264b6a039306261832b695b4069706e9fa1337557dab7556eaac47d,
n 124 5 [149,158,153,156,405,160] 0x9844c3b617e7344c2261276c63c0703640f2036406ca0c0fa14e7d4eea47eaafb56eaac47d,
n 124 5 [149,158,153,156,160,567] 0x1370e8deba4f649ec9a301b1fcae030073e06c81e406ca4e9faab7465dd55f52eaac47d,
n 124 6 [149,158,153,156,160] 0x7fb0dbbd1821837e8d86001fe08007f84c43bd82002bbf9bbb6c438c73430678c76d9bb9a001fe08039fc84c0001af377158039f0334065700003fc305fc192c21c90021c385f997198007f826ee6a47ab158000bde10e4a47e9ec06a700ddc305791aa91fa03,
n 125 4 [740,278,191,209,206] 0x2c40527c0877c35e4ca8afd538ba437447d4a9c491d924b4a193d,
n 125 5 [278,191,332,209,803,206] 0x8a9c54cb1fb286d317470c35e490748ed2043be1af3609c2d3654574b49d3a1a9c50dd2a18012f49da486d343,
n 125 6 [278,191,332,209,206] 0x274409df60004e88139ac0270012f0d81073b0d800978a04e530274404e35c04e35c13cda4c02700b9b140002d4f0002729813a2013800978a0207d0c3618f3d0c50012f0d80838ec41c90041c00169b,
n 126 4 [772,288,261,292,291] 0xad76569536b3a72b407e98dd55f52ed581a6c0da032b0341a6afb57d,
n 126 5 [288,344,261,292,291,773] 0x113403dd800ff49e75b24039c726ec087fc31ef80d8381a6c0e6c069b49d3f556e98dd55f52eaac47d,
n 126 6 [288,344,261,292,291] 0x7f8038012fbb4431f7dd8038007fa2001fe6b165c16d2880097b6c59705b49a001fe530b2f3653000ff44004bc56165c0c560025e6800002fbe001fe881e76344003fca60025e681e7ab34004bc562cb879fab2e4802cb80d65d6c8c597,
n 127 6 [384,183,474,472,470] 0x3af007020f7600e0075e8801d7bec2cbd9bec00ebd101073441c25c0838194c083cd94c041c5620e6841c0c41cd000010afc00ebd103cec68801d794c041c5620e6820e0b2eb3597140165c0620e79f4c107,
n 128 6 [424,171,399,560,425] 0x13b409d1013dd809da004e8813bec0009cd027b2fe60004e88138e3804e000016cf907486c0839d86c10700277d813a20004ebb0273402705970dacb8a00b2e3b10724107
]
def nb40 : Array Node := #[
n 129 5 [127,105,106,121,774,103] 0xa7f6a7f656a601cad7636b30d83386cac6dced4dac7606e3b2b407137000ef03fb53034d95818081f0ce3619c6c1b9d8373b,
n 129 4 [1088,127,105,106,103] 0xda9bab9da9ba389b800778f74d87b8d8671b06e760dcec04dbd4c563619c6c1b9d8373b9b158f7,
n 129 5 [127,105,106,121,103,779] 0x7d863ff158081f2b5d958d83386d661b2b1b73b0371da9b58ecad01c4dc003bc06a736d9caeecad363619c6c1b9d8373b,
n 129 5 [739,127,105,106,121,103] 0x15aecac6d661b2b1b73b536b1d95a0389b80077a1753031ee03bb0ce36bce0dcedaddf7765776576637663ce0463e769b,
n 129 4 [728,105,106,121,103] 0xf742e026de36b35e71ee36e7685dadadc7ba0389b8007781a6c0e6c063dc0cb5c068303,
n 129 5 [127,105,106,121,103,729] 0xa62b00f7604dbc6de61b5986de6367650e3b00e71c7650e7626e001de1c37c06084fc0d360736034d8daf38373b6b7,
n 129 5 [1121,127,105,106,121,103] 0x13f00e5636b30d958db9d80738e3b2b407137000ef034d818f701a6c6d79c1b9db5b94d776637663ce5b3b9b039b03,
n 129 6 [127,105,106,121,103] 0xc87e5600e0207eeca6190beec01c040f9594d6c6df6079ecdf6079c6c25c0f3f984b81e73b3583ce0b676530081f6d81e750edb00f39370f39370f39d8f3acc3d878194c109fcdbec320fcd94c109f81bec0207c56084fc0d761903c0c560103ebb01e70d8f3833800f38ec79c0dc1e7,
n 130 5 [162,157,140,154,163,152] 0x312c74c5ac9085bc561dbb844c22697b4bdd621ae1544d2d274ec91a9c44614e7488dedda91817,
n 130 5 [162,157,154,163,592,152] 0x22a71533389638298ba3e37260ba4cc2df310d79b6536ca6d274f1538a9ba6611e73a5ecc5eb9017,
n 130 5 [162,157,154,877,163,152] 0x6396538a9c420051e004bd2e2d64b097392a71538844c55d94b0aee9fa63742666374c6e98c47d,
n 130 5 [162,157,154,163,152,137] 0x4421305ac0013c96b8be8e261130e536ca6f2bae2af9057ca2776bbf4c6e84ccc6e98c47d,
n 130 5 [162,157,154,163,152,669] 0x441cbe358e93d928b24f69b0ecc27ca6f336ca6d274fd31ba637411fa9e98bf447d,
n 130 6 [162,157,154,163,152] 0x213864afe3659bba26ee6b82f1688648f8b359bba20025e1382ef60800051e6ee5384f36880b0e0025e0c27c84c00024f00004bc323f85725a0b926ee8d7763298044e020b863bf08e330012f0505c9aefd3d80c6e01bb8645f235509d9,
n 131 5 [141,110,144,353,46,107] 0x18e5a2a71533309984b1fb142a4eb3cc435c2ca6d564a8ae86a712184cd0cc654382e86d343,
n 131 4 [699,141,110,46,107] 0xc4b1f310d70b33686632184cc86d34375789549ccc549958c543
]
def nb41 : Array Node := #[
n 131 5 [141,110,144,46,107,633] 0x14c23306258e192fc582e5598a1527caacc435c2ca6ca8ae438b18017f3309984b66531e6b9,
n 131 5 [1122,141,110,144,46,107] 0x18963956628549f310d70b29b2a2bc67890c29ce521d9a1b4d0d4c41d91c3665b32cde66f263,
n 131 4 [1136,110,144,46,107] 0x312c72acc05cfc20335e05e21ae10174d9515d0cc6430773190ca86d343,
n 131 5 [141,110,144,46,107,602] 0x885d60fd801578bf767d5fac3d61c853b29bc8594d853e4326790c0977a198c861333190cc6d343,
n 131 5 [1110,141,110,144,46,107] 0x7ec00abc0077fd8a1527ca6f2165365457433190c29ce52198da68711070267f0ace6f337963436343,
n 131 6 [141,110,144,46,107] 0x1070b2c107028e144318795f705ecd10b05f66fb82e544041c1107758107c94c083cd94c041c1083e420f9083cd907ca4c0838a749820e193fd0d1025dec6530c9dec68812ef432980838220e33041d05c5025de86b30c9be862a0bacc041d910754107,
n 132 4 [735,237,304,244,268] 0x5135277b716e48ed2862605c9e52198ced2871658986ca8bda5edd4363,
n 132 5 [237,304,244,1038,268,56] 0x271cb443137c409c099fc4cb1fb144d49c3698813afbdb85bbd927b1da50fee2431302e4f74a8709d276943,
n 132 6 [237,304,244,268,56] 0xa378013a204efb0002709804cfe0004e88139078b0009c20ef604e13009c83a436041cec360838013bec09d10009c0051c2684e2801df430d8627f431509c36020e3b10724107,
n 133 5 [151,148,736,159,150,164] 0xa9800278dacc36160753fb53fb0800678081f1bb31bb306ea6d606e12e71b037b31da982bfd844c55c338daf3b20dc2beb7,
n 133 5 [151,148,159,417,150,164] 0xb8ca6f2e00f7c2261130cea7f60ce16070d9da9b58ec25cef63b3d8edec53fda98a7089844d90ce29ef38373b6b7,
n 133 5 [151,148,159,150,164,161] 0x2984260b580027ee70dd771b5986c2c0e3b6b8be8e2611308dd980077e536ca6f202e2ae19c6c33b20af9,
n 133 5 [151,148,159,150,589,164] 0x1f6a7f6a7d6a60055e0fda9fda986fad03e073b537470019e3b025de767b3b7b1dbde53799b6536ca6c29d93b6b7,
n 133 5 [151,148,159,150,164,769] 0x14c14cfc60013c6d661b5986f8c050fcecf63b458ecf6764dc76f7e5d9003bf94de66d94d8daf38373b6b7,
n 133 6 [151,148,159,150,164] 0x7be4ce0207f8ca618a7f8c99c00f7ca6007befbaef665301b9c0207dd75dd03821e5fd03bac0207c1015dc3f77c59ac00f7ca60103e13025def60800019eaee1b025de76b30003c3c00f7ca60077e6df603cb8040f820077f2130013cbc0003df0c51e29c19d5dc3600040f8561f0ae06e025de3b,
n 134 4 [1236,262,260,226,245] 0x18963b5760477e101f9f0388d70180b8183157a7bd598d5632f5656ab6d581703ab
]
def nb42 : Array Node := #[
n 134 5 [336,262,260,226,245,923] 0x2213ce69c100e0027e6807bb10f7610159fc80d94d80d903c80f218b7d5679eacc6ab09998d566303017,
n 134 6 [336,262,260,226,245] 0x87658b2e069c28843803c17bb443177dd803843a20b2e0800415e10e530b2f365302cb81965f2597c965c0cd3e456165c0c562cb843a2079d8d1087298000024de79d8cd03cf56683ce0b2e0359754597,
n 135 4 [743,116,100,132,43] 0x6899ebbdb8b72431d3562604c1edab00dcf4873d5e189e189b6eda8bda5eddab63,
n 135 5 [116,100,132,403,43,134] 0x271cb44312fc400e7c4f0c4db100e6899ebaed3100f3f7b70b77b24f618e9ab00f1558981307badab01b9e90e7ab,
n 135 5 [745,116,100,132,43,134] 0x9c72c01d771c3137e74c403cfdedc5b9218e9ab00f15589813078f7abbb4873d5c403c400e7c082bc4cd4bda5edd,
n 135 4 [746,116,100,43,134] 0x4e258e988079fbdb85bd598d562603f3e90e7ab6aecd519af696f4dab,
n 135 5 [116,100,132,43,134,456] 0x7137184e258e18c7cd84ed5d9a267aef649ed1697b716e4b406c7dd8b1802cf6313025df6ddb4c6f697b,
n 135 5 [749,116,100,132,43,134] 0x4c0380027b5766899eba4038079fbdb8b725a0363e35d8c03b189812efb6eda637b4bdc565c054fc4db76dbb4bda5edd,
n 135 5 [116,100,132,43,134,338] 0x889b0c2601c004fcd00f76000e7d218e480700f3f7b716e4863a7aab74c6e823baabea5dab,
n 135 6 [116,100,132,43,134] 0xe7d96165f8d960073e8801cf803c27bb4431b7dd803801cfa20001cfacbb0c2cba471c2cbc58e38165d25977b2cb8b72cba4d3a49dc2cb8c7277165c00e7d10c57ec600e18d3d8d10039f007165c0069c2684e68633fab5d8632fab3509d760b2e7b59724597,
n 136 4 [817,117,41,147,111] 0xac38656f6e5cfb65680e06261032b0300e8f034181844c226577656537b18ef6c81a17,
n 136 5 [117,41,147,583,111,146] 0x17194c391fa9a47089844cad4c038ac38656bb7b537477b72e77b0c73d95a0381807530189840d92b0301d1e068303,
n 136 5 [1197,117,41,147,111,146] 0xb8c01d76a78617e77b537477b72e77b0c77b0300ea603130818f703bb034181a98075300e1130899592396ded9,
n 136 4 [868,117,41,111,146] 0x54c004fded4dd1dedcb9c7ba6c3dc4c063bc05a7c15cbcad762b1308adb6579158f7,
n 136 5 [117,41,147,111,146,572] 0x7130426e308638f15d772b5d8ac2fcef68b3da9ba3bdb973ed95a0380d4e6fb3844c2265776569b7b019bf,
n 136 5 [993,117,41,147,111,146] 0x4038002795aec5617e77b00e01e7ef6e5cfb65680e85e6c03844c2265776569b7b019bf29844c2265776577679cb6f603
]
def nb43 : Array Node := #[
n 136 5 [117,41,147,111,146,359] 0xa61618201c004fc5601eed23e1870c2f618e7b00e01e7ef6e5cef618ef7901b29b01b207901b28303,
n 136 6 [117,41,147,111,146] 0x91ca5c0f3f194b92394c91c01ebbdd94c2dcfdd80392394c079c11e76181e77b3581e78b3580f384c79c11e7098f38212381e718edb079c91ca617bfe6c01c31d7cd94c91c01c079c263ce083ceaee2b0fc5e06bb0c73e062b5775d80f39ec00231f,
n 137 5 [58,5,88,4,84,69] 0x453dc2d3d7a82262b691d48c0003c8c29ce90c724964842dc8c97b6d5806e780eaab130d5ba469b0e7ab,
n 137 6 [58,5,13,88,4,14,84] 0x4550426e30d48c0003c0613c6b88c29ced0002f346b824af3427ae2b492c91aed64842dc8c93d863a407555a6d56261ab748d375601b9e90e7ab,
n 137 6 [140,16,58,5,88,4,14] 0x6258e46a71118539d316b24216e464bdd58078aac4c35646abbb4873d5d621ae1544c8ea0001e9693a701b403c5a7ae1691b45697b4b406e79a0005ed,
n 137 6 [155,16,5,13,88,4,14] 0x201c0013c8cc6230a73b5138073427ae2b4a2c9085b91927b0c74d53750aa264750000fab53dd2d274f1558986add23636d5806e7a439eac075ab,
n 137 6 [16,58,5,88,4,14,69] 0x885b4608070013f15b446bb118539d218e4a2c9085b9192f6dab00dcf05baf44eab130d5ba477690e7abab5e3aa01c1257d42a8991d40003d2d274e03,
n 137 6 [16,58,5,13,4,14,370] 0x5308cc18963959abb3427ae4649ed164845b9218e9748cd3d598d56261ab6d5806e7a439eac8ea0001f5886b85513ab53dd2d274e03,
n 137 6 [372,16,58,5,13,4,14] 0x2a60009ed5d9a13d74a9b592116e4863a6acc6ab130d5b6ac0373d21cf5750697e0309e1544ead4f74b49d380e2230a738ada46911bdf446c75230000f,
n 137 7 [16,58,5,13,88,4,14] 0x2cbe38b8d961448d10891e53049fe891a988c6669c234e332305a00e0021f05d9e00ed89ac3a30a8d86d04079d26b8b8a2cd69892137b09ec26905ec4693ce488decf39ed6d231da18eb631d26d5a21273c01d13a35601d5609971319706ac265dc460008178bb9b561277eac01193eac91cef61ce4d59eea530081782e0f29d515b06a26a820102f06eea88c0205f50002f0081780464f54960102f5b25d490377,
n 137 5 [58,5,90,4,86,69] 0x18af8918586091a739a57523a80007855134c501c8c97b4845b929674f10300e8f748c0626103c80cc68303,
n 137 6 [58,5,13,90,4,14,86] 0x14c23306258e4750000fac435c2a8995a7b8ae20943d3dc3861348c93da2c908b72496495a03ba46033180c4c20790198c0c03a3d28303,
n 137 6 [140,16,5,13,4,14,86] 0x14c23306258f5647564795e204abf8617e72326ad28b2422dc90c7491aa0388d701aa07501aa93a7748eae2c60059e1130899a97b4bdb3503,
n 137 6 [155,16,58,5,13,4,86] 0x48d39cacd23684f5c8c97b4845b92d4072331807089844db76d31bda5ec8ea0001e1544cada9ee9693a74d91c4a6113089b6eda8bda5ec00b3c35eb1,
n 137 6 [16,58,5,13,4,86,69] 0x538918586091a739a01d7647861c30a431d2464bda422dc90c74c58c00b3dd2300e113089812afe5731bda5eeb10d723a8000785513add8250f55274e03,
n 137 6 [166,16,58,5,13,4,14] 0xc4b1cae201c5617e74a2c908b724ad01eacc6ab130d595aacc61cf575886b855132b0423e0315e9693a70194e2230a739a911bdf447575230000f
]
def nb44 : Array Node := #[
n 137 7 [16,58,5,13,4,14,86] 0x145c234e6646331a709182cbe38b8d96144ac24bf95b48cd049fed2b1180023f15d82effbb6c4d61d18546c3682f62349e72446f679cf6b698b8a2d6e2d312426f613d84d2125b631da18edb49a21c46000177c43a2c61267d8c002dfd8c108e2608e0b18998cd0935ebbcae6b1dd98c946ef646e4b19ec1bbaa23002efd4005fc00bbe0016feb60d44d50400bbf51580177c176f8aead5496005df5b25d490517,
n 137 6 [140,18,58,5,90,4,14] 0x312c7ac435c357e74c5ac908b7252ce9c0c03c40626103a80eed283032353888c29cf5230000f488ded57100f14f713089d4acd4074958074791bc7018af,
n 137 6 [155,18,5,13,90,4,14] 0x40380027d53750aa265689c03a7b870c26a5164845b924b24ad01c8cc6230a73d48c0003c062bde391a446f710189840f2039b2b0300e8f4a0c0dd2303,
n 137 6 [18,58,5,90,4,14,69] 0x8858608070013f34ad55dd42a89a5164a2c908b7252ce9cac0c03a3c1487d1380c4c207901dda506060315ef1c4601c128788c29cf5230000f488dedd,
n 137 6 [18,58,5,13,4,14,335] 0x8aa084c6b8009fb53dd769ee1c30a49648d76b2422dc92b407c80d6c0d360313081958180747a506075230000f0184f1ae230a7380c57bc723488dedd,
n 137 6 [327,18,58,5,13,4,14] 0xc4b1cad769ee1c30a5164845b925680e069b0189840cac0c03a3d2830323091bf1118539c062bde391a446f6e86b8551334ad549d3b207364750000f,
n 137 7 [18,58,5,13,90,4,14] 0x597c7171b2c28d4a61253d10499e53aa2b60d44d5056c265600e0021f05e3e00e5714f76180087cd3b0cac104b749ae2e28b35a62484dec27b09a42496d2ea4b0231f4d496d8c72b0c76da53dc0d1068de00e89d10300e030402df89802df8206132eea81a8b800010f8495f01a7b80087c0c9837b4192067b2344032be0bb7d12353118cc032be69c66460837711aa0195f00087c560087d3dc8c5669c9237b11920195f04b7,
n 137 6 [140,18,5,13,4,14,84] 0x22a8206171832b8d701f3fc30bf3a49648d76b2422dc90c74d5918000780c278d71184cc46ab23488ead9a818d79b767089844cd4bda5edd23ab,
n 137 6 [155,18,58,5,13,4,84] 0x5411368acd09eba4964845b92d407aa6c03844c226dbb6a6ded2f75230000f2309988cada46911bd98ea35d1089844db76d0d77b4bdbb3918d70184f,
n 137 6 [18,58,5,13,4,84,69] 0x111af50b0c35044cd00ebbae1870c290c724964845b9218e91af36ece03a807089844c07cff2ba6ded2f60309e35c8ea460001e4613311dd824af23488dedd,
n 137 6 [341,18,58,5,13,4,14] 0x235c004fda35c039a101a6f48d76b2422dc9680d8f81a6c0626103680d3683030184f1ae2309988c2287b48d2237b7511af50aa269ee9693a7caa064750000f,
n 137 7 [18,58,5,13,4,14,84] 0x4b713542b60aa265b00047c6bb8cd3f18435da124bda57515824cf2b6aa0008f8d75d82f2fbb68d7358746151b0da0a4b6975258118fa6a49ae2c6ba2cd691ae484dec27b09a424b6c63b431db693443ab36a2e000023e110bd361ae0011f9b04004f898004f8336269b34249faef2b9b37769b242bbd82b93367b06ee235402c3e0008f94c008f86b91a988c660161f34e3323088cd00b0f82e0f348c5669c9237b11920161f04b7,
n 137 6 [571,18,16,5,13,4] 0x6b0e8c2a361b41484dec27b09a424b6c63b431db69340c1a89aa08184ea2b03680c575340c970694192c0c9231999708cb8cc8c22336acad566918aeac9237b119356f6ab548c0c46ad580e20e589b2c1889a26807bb00736376892d6f66b262f6880d4e6ca6038a6d4c471634446a663,
n 137 7 [18,16,5,13,570,4,14] 0x2cbe38b8d9614443a2cae16efd13a2caee5d6c134e2634e0ad84da00e0021fcae00ed89ac3a30a8d86d072b8021fbb69cba4d7171459ad312426f613d84d20bd96d221c903eef7b017df4b6c63b431db69340ca60102fcae5303880c1a89aa08184c06ee2b03680c575340c970694192c0c92344032bf95d12353118cccb8465c664608109cdab2b559a462bab248dec464d5bdaad5230311ab5603,
n 137 6 [571,18,16,58,5,13,4] 0x684f5d2116e4b501c2261136ddb6ed2f697b0aa2656d4f74b49d380c8c266232b691a446f6aba91817089844db76d45ed200e88070d7ac48d153,
n 137 7 [18,16,58,5,13,570,4,14] 0x18e5a216f3e20047c2261136c4039a13d75da62d64842ddec93db501e201e201c2261131776e570043e97b4bdd621ae1544c0d8fcada9ee9693a70191a9c44614e76ee232b691a446f6aba91817
]
def nb45 : Array Node := #[
n 137 6 [992,18,16,5,13,4,14] 0xb8c01d7689f0c2fce94592116e4863a40d3603540ea0355274e46631184cc46ab23488d56460001e8844c2266a5ed2f6cd40dd23ab,
n 137 7 [140,18,16,5,13,4,14] 0x165f1c5c6cb0a395c01eee2bb007cae8ddb0cc38461d87760a4d7171459ad312426f613d84d21249dc63dd86393ba57606530403f8493f2981c4060d44d5040c260010faec195c0c970694192c0c92344069de126bd12353118cccb8465c6646080043f76ab069df5646bbab248dec464d5bdaad5230311ab560310e882f4f00744e88870075b04d3898d382b6130cae024de4adbd96c910e7b2ef501fcf01800043e027deab00021f,
n 137 7 [140,18,16,58,5,13,4,14] 0xc72c01d771c30bf3a62d64845b9218e988078807089844c010fe57bb4bda5eeb10d70aa275bb092beaa4e9c0646a711184cc47761277c8d2237b55d48c0bc403c403844c2266a5ed2f62ef55b0010f9a70021f,
n 137 6 [569,18,16,5,4,14] 0xb2f8e2e36585149ae2e28b35a624bf3bd84f6fce9040ca73714d94c0e20306a26a8206260325c1a5064b03248d1635331a246a6231999708cb8cc8c2ab248dec464d5bdaad5230311ab56036a37601d768b4039a0d189a8c16899a4edbdb6c96bd9aa95818ad5680cac46dab344656ab,
n 137 7 [18,16,5,13,4,14,635] 0x44e0047c03c4e5c4c69c2b6081f1f8980bef8597c7171b2c28ac385bdf69773595d138bb80023f15da27bb6c4d61d18546c3682f65b4887240fbbdec05f7d26b8b8a2cd69892137b09ec269092db18ed0c76d8b0e02ebf55b54a73714d94ea8cd835135419b09d456005df44e2bab5525857482b92ea4a27019ff235b11a2c6a663448d4c463308e104719918446680587d139a465663248dec464b1bd98d5239b11aac69b,
n 137 6 [569,18,16,58,5,4,14] 0x312c74c5ac9085bc403c403844c22697b4bdd621ae1544d2d274e032353888c29ce911bdaaea4605dabb69eb85a80e95d9abb15b48cd2b,
n 137 7 [18,16,58,5,13,4,14,635] 0x713042712c70b7de68021f6aecd09ebbd927b8b592116e4b501ce5e289c008f844c226dbb6dda5ed2f691d5886b855132b6a7ba5a4e9c6ee2353888c266232b691a446f663a91817,
n 137 7 [155,18,16,5,13,4,14] 0x252fc601dc652e10076803dda275d8038008f9ac3a30a8d86d05238f1601d1638e900e484dec27b09a424b6c63b431db69340011f00705879b06a26a833613a8ac0323e0d1bc5756aa4b0ae905725d4900047c01c11388c6611c208e3323088cd03f7f849cf348cacc6491bd88c9637b31aa473623558d36161c05f7c134e2634e0ad84cbb9a0bd3d7795cd2eebb10e4adbd96c910e7b10f50175f4d800023e033fe6300011f,
n 137 7 [155,18,16,58,5,13,4,14] 0x40380027b576684f5d28b2422dc96a038011f44e01c2261136ddb6ed2f697ba8070885f50aa2656d4f74b49d3a6c8c038499f1184cc4656d23488decc752302e8844c226dbb6dda5ed2f672f55b0008f9a70011f,
n 137 7 [18,16,58,5,13,4,14,69] 0x221618201c004fcd00f760047f0c38614863928b2422dc90c737705e9e89cddc03a2700e113089977bbcaf7697b4bdd4d3824cf540382f2fa85513add82f1f55274e03235b049fe2300e0bbfc4613311dd82ecf23488dedda91817,
n 137 8 [18,16,58,5,13,4,14] 0x23ecb5be344d3f1b2c0047d10011f0070043f7688460fbb0070011f4565d8634e08d3b0cb608008f9acf3c5a2b7166b0011f456d2135b7b056dec26b69040087db679c639ab631db60043e68008fa21717c2dc780385c2f0645e88008f803acb8234e131a70565c260043e685c1f0b81ebb0b7fe0c83cd0021f5dacb925b3d96c95973d8008f94c25b83cbf298008fa23ce084b7a8212dea2b096e0f33c5612dea4b12dcb64b12dc028b91a2145c24dfa2145c8c6628b8d38cc28b919a145c228f9ab6462b597256c8cf6b6464acb9ec0012dd6c8c4b7,
n 137 6 [16,5,88,4,86,69] 0xbb9b56a2e00039e151e1b586a30b4119733ab198cb855621cd63517000063ec62ee00063ec63308e10454f19b182091c31cb6969ec39d3564873bdaad2137b09ec26905ec0c87d2c648190fbd812afe4f1c0da033c7c9a0ddd558703ab01839136410309837701b2be40957c0c970694192c0c9,
n 137 7 [16,5,13,88,4,14,86] 0x28b8465cceac6632e1ab0597c7171b2c2888755b18bb800031f005ef31a20031f631984708238cd8c10000017bd10063e89c18e7b626b0e8c2a361b4105177b0e74d5921cef6ab000c7e28b5b8b4c4909bd84f613482f646e963248ddecc6000e7b431d6c63a4d06eeaac381d580c7de6e29b1f703880c1c89b208184c1bb80d95f2c6c9e381b40678f9340c970694192c0c9,
n 137 7 [403,18,16,5,13,4,14] 0xb2f8e2e3658516803807f3dbb803b626b0e8c2a361b4149ae2e28b35a62484dec27b09a424b6c63b431db69372539b8a6ca79466c1c89b20cd84c01fcf35bb8af2d649615d20ae4bc9246880d8fdbba246a6231999708cb8cc8c22336acad566918aeac9237b1193567b0006ee8b7729b77444394d6d8669c234ec35b0401fcf2b2d9a5dc5621c95b4b2d9221c96195c09f3d565dc8c5dd56b623,
n 137 6 [18,16,5,88,4,84,69] 0x1153685b4613044c56d5300ebb0039f09985218e492c9085bbd92f6a6d53680c22611301f3fcae9b4a5a5b560005f56b0eab099d5ba90e755cd824afab,
n 137 7 [18,16,5,13,88,4,14,84] 0x11130426e3005ef5870039f533eea6661330b4f1cd530615e684f5c5692592a6d64842ddec93d863a406a73635c22614d9a7cae9b6bc76a5a52d356b0eab533eeab099d5badab0005e90e755cd82e0fab
]
def nb46 : Array Node := #[
n 137 7 [18,16,5,88,4,14,69] 0x1770a8f0dac35185a094bf18077194b8401c439b76a2e0000c7c017bd7600e0031fbb1998708c38ceec1048e18e5b4b491c78b00e8b1c748072426f613d84d20bd93ba6ec92777b5de4f1c0da033c7c9a0018f8074d830af9b0300e0307226c82061306ee03657caec0c970694192c0c90000017bc01c018f812af0639f5601d563332e119719d58205dd5648e77b0e726aded56a804abc1767ab5603,
n 137 7 [18,16,5,13,4,14,370] 0x2f7a9c54dc234e0005ef5b0597c7171b2c005ef0200f6ad9a00f7715d803b626b0e8c2a361b417b4a748872529deda5d238f171458e3a62484dec27b09a42493b8c7686393ba4d06ee03657ca5b818fbcdc5363ee07101839136410309e4f1c0da033c7c9a064b834a0c96064a270257fab5b55a2c601cc68d5807558cccb8465c67561319b5776ab358d775648e77b0e726aded56a804abc127fab5603,
n 137 6 [372,18,16,5,13,4,354] 0x2d519aa36a4f649ec90c7481b203640ead4f74b49d3d58cbaac65eadb560005e90e75581d6ad6d4d158ecbe315b6ed2f697b03c81e5dab63,
n 137 7 [372,18,16,5,13,4,14] 0x18fa9b8c1e27f18000c7d4d775deedaa66b0e8c2a361b4149ae2d4d166b4a992137b09ec2690924ee31da18e4ee9340ca7360d2fd36530031f01839136410309e4f1c0da033c7c9a064b834a0c9606480063e53044eab1999708cb8ceac26336aeed566b1aeeac91cef61ce4d5bdaad502e3f8448f56ac0600bdf15b53017df199a70400bdeb60977681007aec000c7c4392b6f65b24439ec0ddf2b80cd3b2b75604afe6300031f,
n 137 7 [18,16,5,13,88,4,14,354] 0x11072f8c017bc69c003fc1e27e5b975b1a7e36a8cdcb52e6a8da2b49ec945927b4bd927b0c7481b2034d80d903c80d96a7ba5a4e9eac65d56a5f2d5632f56eb6ac0017a439d56075ab,
n 137 8 [18,16,5,13,88,4,14] 0xc7d96b7c6883bbfe3658018fa20063e8d770b99e5300bde0c33d10031f2996c675dcd382017bcd38cc79c10031f00702ee0ef7c01c0bbb58605de8d860bb8a2e00063e6b3cf168adc59ac00c7d15b484d6dec15b7b09ada415b7b4a73ce969700d23cf3bdb4b80bb9a2eeb631c1770031f298102f9b441df7cd94c00c7d11e7040817e426002e5fabb85c8fc8102f034b7005ef0641e06aee96e02ee68bb9e382ee0785e4b2d925b2581e17920063e885170771e88517ab19851732e33145c0017700a2f5648a2e001a4780817aa145c228faa0205e03,
n 137 6 [359,16,5,13,4,311,14] 0xadf8f4ce258e0b576dbb37ad3301f9f4c403cffa48370f49ec90c7481c435c8d50180b81d5a9ee9693a732f100e5beaac13078cb99958cbb4cba463a40c0b81817,
n 137 7 [18,16,5,13,4,311,14,69] 0x111a75b44e6ee01d4b807335b34e3300ea5ccc13403dd8125fbb1875d8c399a431c900e01e7e0c3bc9031be93316e4863a72036536036406c81e406ca4e9c1dd78cbad99704732ee999979ce11c65eed2f662f503017,
n 137 8 [18,16,5,13,4,311,14] 0x24be883ce0d385b0125f6583ce069ccd1145c00497c01c0667dda20f7beec01c0497d1079c01a70079c0069c66024be6b03cf166b01e74a72db4b80261e3ced2e1e7496c661e716e5b1980667b6c0f38c76d806679a024be53034f36530125f44079d2dc03e0f00b61a7c8007c1e0199e2b034e062b00ccf340f87c96005b240497d10a2e11d10125f298000bef8cc028b8473428b997340333c5607c3e48a2e00098780947aa28b8d3aa0251e03,
n 137 6 [18,16,5,90,4,86,69] 0x895c4ac2c30466134ae201d7691c2261134a2cf64bda422dc925a4ac0d3dc0c89c0626103652d2969895c4add3309998d95cc6f6931818250f03,
n 137 7 [18,16,5,13,90,4,14,86] 0x5308cc18e5b2b913923c4fbc42261132b3c715c418ff8ac386566bd927b4592116e492c92b4070322701c4fb80c4c206c9581cf74b4a5a5d8b18017f3309998d95cc656f1cad2f69318182edf03,
n 137 7 [456,18,16,5,13,4,14] 0x2cbe38b8d9600175f44ddeedb1358746151b0da0a4d7171459ad312426f613d84d2125b631da18edb49a00bafa291ca607101839136410309e45606d018af268192e0d283258192468b1a998d12353118cc238411c66461119a07bbf6ee6919598c9237b1192c67b00177c0c4691c8d8c0600bafa996d110e535b718870a9bb8d6c12ee6891dbb9a5dc5621c95b4b2d9221c96161c159fcc621c8ce5cc6b623,
n 137 6 [166,18,16,5,4,368,14] 0xae201caf0e20027e0a51649ec93da40e21ae56034db20349d3d598ead8d5657578603f3e90e75581d6aca71a35b2b35eba8f0d2f697ba81d40faa3ab,
n 137 7 [18,16,5,13,4,368,14,86] 0x5310e44e48f1cb8e1913b0e39786083dcf51977a3187a3370e8debbd927b45927b24f64d180d8f81aa03886bcd80d36c81e406ca4e9dd8b18017f6304731823e1d1987a331bda5eea07503,
n 137 7 [18,16,5,13,4,86,69] 0xbba201d45c00073c2cbc38b0d96188252e6601c6652e10071cb844e00f765dd7600e001cfbb6198708c3b0eec1048e18e5b4c4f638e900e48e3bd803a426f613d84d21249dc63dd86393ba57791f703880c7df2883775561c0c0380c1c89b208184c001cfbb01831ff03caec0c970694192c0c900089c1cb98c6611c208e336304001cf5da270255e0c73d8eecc64a377b237258decc6a804abc177faac603,
n 137 7 [166,18,16,5,13,4,14] 0xb2f8e2e365800803d148e00e57115b0c0039e0f73d86560a471e2e28b1c74c4909bd84f61348496d8c72b0c76da456063ef3714d8fb81c4060e44d9040c27915818211f018ac0039e064b834a0c96064d5a2c601cc68d5807558cccb8465c6756080039e56ab48f56c62bab2473bd8739356f6ab541063e125fd5ab0180401e01cb689770075b198870444eb608005ef697256decb648873d889c48e227091cc621eace5cc6b6ab
]
def nb47 : Array Node := #[
n 137 8 [18,16,5,13,4,14,86] 0x51724734e15b337c722734e66b617c7039744e5d961cb92385a5f2b44ed17744ed0619ed247177039744e5c1eafdd872e03a9ec344f46083d7fa36180ea78248e94e79d2d2e003b79e77b697039744e5d6e2c39701d4f09adbd82b6f61301d4f040073db679c639ab631db60039e692385a4f032274b72270645f52474b7039744e5c7dc39701d4f0402efe42600187f800e78ac02ef819a0f6bc0c560039e68106f92cb6496c96041be480072e0145d8c66145c238cc0753c1001cf3428b83b8f340073c56041be48a2e0003b7802efaa145c24dfaa00bbe03,
n 137 6 [338,18,5,349,13,4,14] 0x54c004fcad762b0e195810efa9e42c83d4f019cf2bca5a9b59d3844ce9cad01c9e98dd099baabed5baab76ae0c15d061c3836a0cac43c180c0dd7a0d2eafb57d,
n 137 7 [18,16,5,349,13,4,14,69] 0x442c304038009f9a01eec0857e1870c2b669d6cddc039c700e10311f029fe9deed3bdda59e75b2580738e4b08992eed3ba5920f4fd0669e0c15d062610574185701a5c1ba7eaadd31ba1337557dab7556eaac47d,
n 137 8 [18,16,5,349,13,4,14] 0x215ecb0b2fc6cb010af44042bc01c06afdda20f4beec01c042bd102d82b2ec301b2f04042bca62cb85b01a704b2f4dc0167f2cbfc700d5f158b2e0b65dcd010af358d2e0b696880d9784c6975970980d978201abedb1a5c16d2cd0096f0653096e15ca60215e880d978225b8002cfe01abe2b096f062b00d5f3400697012dc042bd105b6344042bca60365e332d82b2e3301b2f040357cd05bab340357c560b2ea2e01b2796d45c69716fa001b27825ba0d2dd6c8c4b7,
n 137 7 [583,18,16,5,13,4,14] 0x165f1c5c6cb0a2d007009f7b770076c4d61d18546c3682935c5c5166b4c4909bd84f61348496d8c76863b6d268194c09c3eddca607101835135410309d45606d018aea68192e0d283258193d458d4cc68f54dd1984708238cfa08027de2b6ee6f4acc64f5edd258cf6000ddca689d16ee5310e8ad8269ccc69c15b198027ded4b715ad9a21c31d6d294e18e21c95b01977a8bb80d6d50657,
n 137 6 [18,5,90,4,84,69] 0x5dc560696e00171e000e7d860415e12b09802df840c1005bf130188715cda5b800034f9b17700034f9b04c38983a8f8336134b6c6395863b6d2564a0d2c0c968348192137b09ec2690920519e97364b028cf480f9ff4f1eacad5678fd158ddc0b0e06e8cccb8465c67d046ee065701f3fab27af6e93567b,
n 137 7 [18,5,13,90,4,14,84] 0x25b89802df840c1005bf130180069ea6e334fc612988701cd8bb800034f6574d94c0069f3608009f130009f066c2600032b94f2bd870625e56a62b61802e3cd3b0cac104b74a0d2c0c9683481926b8b53459ad2a6484dec27b09a42482ba5cd92c15d3364b6c6395863b6d22b1bb8161c0dd1f76353318fbf54dd1999708cb8cfa08ddc0caf36e9e3d595aacf1fa2bab27af6e93567b,
n 137 6 [327,18,16,5,13,4,358] 0x84c256db15870cac913089876caf6cac0d0603130819581a7b81a0c0eadd5584cdd55f6add5588fa21e253089844cd2b6be8e6b8b640e6c8fa47d,
n 137 7 [18,16,5,13,90,4,14,358] 0x884260b8d95cb610e0f47dac43844c22656db15b59c715870cacd25ae2fa389844c316cae8b2bdb2b034180ce3b580c4c206c9581cf7034181d5baab31ba1337446eaafb56eaac47d,
n 137 7 [18,16,5,90,4,14,69] 0xbb80039f618105784ac1297e300ee3297080388715dda5b800034f6575d803800d3eec130e2630e0dd84d2db18e5618edb4959238f1601d1638e900e484dec27b09a42493ba5dd92c9dd2bb000195c01f2b811ff0625e0601c060805bf13005bf040c2605dc064b834a0c96064f4f1eacad5678fd1580069e01cc60c7fd8fa01dd1999708cb8cfa08ddc0caebbab27af6e93567b0047fc0c460bc7c8fa03,
n 137 7 [18,16,5,13,4,14,335] 0x195e2a6a6e26a6e15b054dc4df1c252fc6a6e3297195c074fcad6c5600f76a6bb0072b5315b0cc38461d86560a4b6065710e49ae2d4d166b4a992137b09ec269092db18e5618edb161c086fc0d6c06539b00e9b298180701820027c4c016fc103134d8ac0eec062b9b5d8192e0d283258192377032badba3eec6a6631f7ea9ba3332e119719f42e9e3d595aacf1fa2bab27af6e93567b0047fc0c460933c8fa03,
n 137 7 [327,18,16,5,13,4,14] 0x597c7171b2c00069f15dc27bb2b88ad8661c230ec32b040034f8a2c1e8fc5a62484dec27b09a424b6c6395863b6d22b000d3d10b0e0304004f89802df8206269b1581dd80c5736bb0325c1a5064b0327a8b1848df31a20069ee8cccb8465c67d0ba78f5656ab3c7e8aeac9ebdba4d59ec05a6f03118494f23e80d95d4d6e2f8e09a7131a7056c265dcac074fd7600069e21c96b64995c439221c0c086fd3600069eb62344ee995d6dd,
n 137 8 [18,16,5,13,90,4,14] 0x84e69f8d960069e8801a794e1385a9f472b8316f29801a7a202c1e08d384c044bf0160f09801a780381770743e00e0069e880b07b0c1771a76180b078225b8001a79acd3c5a20ebbe2cd60069e880b0784cd3bd8269dec2602c1e0a13ada4d3a5b4bb2bada59a74b4b80bb8ac5ddb60bb801a794c25b83cff29801a7a202c1e0896e00225f8002ee012dc0c9612de0c96071fe4801a7a20657d8ca60f6bd8d10034f2980b078cc69c11a71980b078284e16a3facaea2ecae0c83c8d09d45c05dc562ee78e0bb81c7f920657fa7b00169fc12dc0696e0f33c8c4b7,
n 137 7 [572,18,16,5,13,4,14] 0x597c7171b2c0033fe89bbddb626b0e8c2a361b4149ae2e28b35a62484dec27b09a424b6c63b431db6936a539b8a6ca75466c1a89aa0cd84ea2b02a17b7715d5aa92c2ba415c97524019ff298227746665c232e33e85d36acad566f457564f5edd26acf6001bb8033ff14b729adc4b609a7331a7056c665dc56ddcd6ee2b2ee688745ada529d1621c95b4d887a9cba6d6d50587,
n 137 6 [341,18,16,5,357,4,14] 0x2a60027ed536b3427aed6a6d6a626113092069b0189853603681a0c0fa637429ced74c6eaac47d454db6261db10ed15c076d8c7cb6c0c8fa47d,
n 137 7 [18,16,5,13,357,4,14,84] 0x11130426e30adac3801cfa9b5a989844c20e7fdb65df6c9ddb617e73463ac3863a9b58c713089849db18f01c06a73635c22614d82ba6d3beda6c15c63f446e98dd09998dd31aafb56eaac47d
]
def nb48 : Array Node := #[
n 137 7 [18,16,5,13,4,84,69] 0x177298074b7000b8f00073ec3020af0a984ca5c201c1297130071cb8b0e00f765dd7600e00b8fbb6198708c3b0eec149ac63a98639ad2a648e3a5807258e3a40392137b09ec2690924ee31eec31c9dc000b0e0e5d3608009f130009f066c26005c7aeec3811ff0625f37769b25857482b92e6c9e8fbd5a9aac7dfa531bb8161c03ba3332e119719f41002e3eed560c2beafabbab27af6e93567b0047fe6c460bcbc8fa9b,
n 137 7 [341,18,16,5,13,4,14] 0x4a5f8d4dc652e001d3f2981d3f0076a99ac3a30a8d86d0526b8b53459ad2a6484dec27b09a41002e3da18e0e7fc63a4d0329cd8074d94c0c0380c10013e2600b7e08184c00b8f34195c0c970694192c0c9e8fbb1a998c7dfaa6e8cccb8465c67d0ba6d58450f559a00b8fab27af6e93567b020bfc0c46124bc8fa030074fc03a5b94cbb803ad8269c4c69c15b09865769725ad9258710e49774d887033974d9770181bb961d6dd,
n 137 8 [18,16,5,13,4,14,84] 0x4b70039f5375877c700fabecb89be381cb94ce5cd3f1872f61da16afdb61cac5dec3958316f2bb0ed1770397299cb839dfbb0e5c0727d8634e08d3b0c0727c10039f5b49a74b6975875b4b34e96970397299cb9ac39701c9f099a77b04d3bd84c0727c100b8f6d9a718e6839ef18edb00b8f34003970096f360896e001f57805c78ac25b83cff15805c79a0447e4b096e15c960447e4801cf85aafeac3a8bac38322f2302c3fd5170397299cb8fb872e0393e331a70469c660393e0805c79a0587eac560efbeacd00b8f158111f920587fa7b000793c12dd3696e0f2fc8c4b7,
n 137 6 [18,16,5,13,4,14,991] 0x44213040380027b5762b5d8ac2fce90c725a2c961132595a03e536ca6f21644c0673caf2008de9792374466374266eaafa96eaac47d,
n 137 7 [978,18,16,5,13,4,14] 0x597c7171b2c2895803a77893b80395c456c301737adb0cac14b3580e73c5b4b892c2631c218e134b092db631cac31db6962bc94e6e29b29e519b07226c83361300b9bc9de0b8af24ee039cf016c31fa8b1a998d1ea9ba3332e119719f42e9e3d595aacf1fa2bab25f463ba4bab0c7eaa47911abd6443803905c2d67803887442d854dc262d805cde563ce4ee5dc56b618e02d92c00b6235b745b,
n 137 7 [405,18,16,5,13,4,14] 0x2cbe38b8d9600108f8aee0bddedc5b6c330e118761ed8200847a22d8c7456c2631c218e135b062db631eec31db716bb0329cdc5365303880c1c89b208184f2db03bb01b6f2bb01cdf80b618fd458d4cc68f54dd1999708cb8cfa080635fb6ab5babeb6c039bf0c7007fdfeaa460623540016c15b098b65df6c0817d7600084783087a2c008478d380c82f95c0669d90b6635b745b,
n 137 8 [18,16,5,13,357,4,14] 0x108f6582df1b2c016c2d17a20b6e5d10165f0996c12d84c0597c10108f00702ee9dc01c0423d10165f6182ee5b6180b2f8201a5c639ac69705b18e880b2f84c34b8c70980b2f82000bb80d2e0211e5334f368839ef9b2980847a205b0980ad7e05b0b19f9002da5b80bb93b8bbb6c1771a5c00b618e0211e882db1a20211e530165f1996c12d8cc0597c116d8cb6a2e0193f96d45c05ddb62eeb7560bb834b86380064fe0883ea82d91aa0883e03,
n 137 7 [18,16,5,13,4,568,14,69] 0x881f1f9e75b37700e71c0389b0c26e31304d00f76041feec9dd76278626f618e7b00e71dec9137b16ef618ef7901b29b01a0c06c81e406ca0c0faab74c6ab755632eeaafb56eaac47d,
n 137 8 [18,16,5,13,4,568,14] 0x83f9ac5970b60f38083fb2c3e3f1b2c041fd11a5c0041fc01c0e67dda20e6beec01c041fd1165c00b62ee0f8e137c7618f8e020fe6b0d2f166b0107f44007c700d2ef6db0d2e31db60399e68083f94c2cbcd94c041fd1005f7c00b696e0f8e13001427c0733c56165c0c560399e6834b9ecb2f0634b8083fa2079d8d10107f2980024de0224f96d45c1f1c261e732e3e380e679a079eacd01ccf15834b9ec00449f037ef542dacbaa06fde03,
n 137 6 [18,16,5,13,885,4,14] 0xa980027a201d4c4c226100ebb53c30bf39a96a6d64b0973a431c9618e96043bea603640f203640790046f4b03e98dd09988dd11aafa96eaac47d,
n 137 7 [989,18,16,5,13,4,14] 0x853ca6001ffc6129b471eed4d7638ed53358746151b0da0a59ae2d4d166b4b532584e2c28b09a58496db018df8b696680429e38e21ca60671c060e44d9040c2791581b4062bc9a031bf016d17d1f76353318fbf54dd1999708cb8cfa174dab2b559bd15d592fb16e92ead17d548c0c46af406010a794c438e38872985b0a9b84c5b2eebb04385aef5d977356d1602d92c00b6235b745b,
n 137 7 [137,18,16,5,13,4,14] 0x252fc6d6e329700102f9ac43803b5acd61d18546c368231cd71601d166b18e00eb61318e10c709ad82000f79a2dc59a066b9b00e9b358180701839136410309e45606d018af2680e17c05b0c700817cd648ec7d6b746665c232e33e85d36acad566f45601c2f863802d7ff55230311abd018040be00e21cd65dc01c5b043ad84c00b68b016c638d3a6c10f61d360870b6ab5b745b,
n 137 8 [18,16,5,13,4,14,358] 0x697016c25b7c716c4cb6f8e072e6b3975be30e5c21c3f37b400b62ee072e6b3971c70e5c0b6096d860421e080072e034b8108784c34bc584c0843c1001ef6d8d2e0b716684385b0f03002da5b81cb8e39cb9ac39702d84c00237f001ef159a703341d77818ac007bcd1a5c00b68b0874a72da8b802cde5b5170397359cbadb1872e0421e332d825b198108782003de682dd59a003de2b0697458002cde060dea82d91aa060de03,
n 137 6 [18,16,5,13,4,14,988] 0x110b0c6601c0013dabb35766999eba4f64a2c93316e4b406c7ea03553603640ead4f74b49d3f4c6e98fa2ce67d023bf6f52ebdf447d,
n 137 7 [987,18,16,5,13,4,14] 0x19b2c05c7e1a73345a00e61e230e00ed89ac3a33351b0da3349ae2e28b35a624b0decccf6c348cc0242f345b49a06539b8a6ca6071018cf386c8cc0d8793c703680cf1f268192e0d283258193d458d4cc68f4a60171fb0d6c67d6180485e30f05cde9873193d7b749633df55230311abd0188700744e885b1f00710e8805c7e335b6180005b3d816c034ea9a701801a7,
n 137 7 [567,18,16,5,13,4,14] 0x3b3d10d38003b3e2bb84f77468ddb0e8f8d46c3bb71a4d7171459ad31258634e7b61815ef924ee31e8c31c9dd2a30329cdc53653034402bdf61802d9f80587ea342703ca8c0c970694192c0c9ea2c6a66347a53015ef8069f0dd51d5ddaad47d5dd593d7b749ab3df55230311aa0034f860aedee30003b3c075fd76001d9e21cf60025e5b3d8069d3669c061a75b55a277402f7aad6dd
]
def nb49 : Array Node := #[
n 137 8 [18,16,5,13,4,368,14] 0x69c2db7a2069dcba201d9ecb1f1c0d3e1a2005de8c01c0bb98700700ecf44007c7005dc03b3cd679e2d15b8b3580767a20025eb693cef6d2eb6f6b6f679d2d2e3e3869dedf1d863e380bba8c5dd6c6382ee01d9e53034f365300ecf44004bd4dc69d2dc0395f1a74b707c76180072be02eea317734e060bb8184f92cb6496c960613e480767a2b6c65307afec688076794c004bc2daff40069d45c7c7001a76180bb8c38bba8c1770309f256fa7b0016d3c0e5bd55b23018d3aa072de03,
n 137 7 [18,16,5,13,4,14,69,370] 0x16dfd108cc1618201c004fc0803cd00e44f861c30bd927b0c725164845b9218e9c80d901b29b01b207901b293a7e8005ef31aac266635598c39d56075ab,
n 137 6 [18,16,1042,5,13,4,14] 0x18963b576684f5d316b2422dc96a03a9c54e211308995b4ada9694b481a6c06261032b01b52d29696402b7e2e8539c08efdbd4f4c5fa237447d,
n 137 7 [359,18,16,5,13,4,14] 0x165f1c5c6cb0a2d007bb8aec01db1358746151b0da0a471e2e28b1c74c4909bd84f613484927718ed0c727749a063ef3714d8fb81c4060e44d9040c2793c703680cf1f268192e0d283258192012bf80382277466012af0775e33e8201a1faedbb9bd5d8370f27a7b0057ffeaa46062357a030095fe22ee00eb712db0cddc69d86b612daec43b4e5d76b668870c75b4a5386388748d380c6ee170fc0669d90005ef,
n 137 7 [18,16,5,13,4,14,69,335] 0xbcbe53130426c304038009f80e9f8ac03ac3e1870c29259218e4a2c908b72431d390cae9b01898536034da52d3d11baab74c6e84cdd55f52eaac47d,
n 137 6 [18,1163,16,5,13,4,14] 0x18963b576684f5d316b2422dc96a03e621aebae2ae0339e9ee9693a78a9c54ccc2661695b4ad2f697bae40756635584ceadaab2b4873d5831bfd6add,
n 137 7 [338,18,16,5,13,4,14] 0x252fc6a6e3297094cac01eed4d7600e56a62b6198708c3b0cac149ae2d4d166b4a992137b09ec269092db18e5618edb48ac021bf007058707a9e0e42600bd5e02f4faedbb8af376c92c023fe0f4fc97927a3eec6a6631f7ea9ba3332e119719f42e9e3d595aacf1fa2bab27af6e93567beaa47911abd64021bf5317700710e535b619a70a9bb0d6c12eebb10e5672ebb2ee2b10e18e6ee5b0c710e48657517558ddc2f3faad6dd,
n 137 7 [18,16,5,13,4,14,69,1253] 0x635e6b084c1618201c004fc0817db601eec0847e1870c377018df18e01c03cfc4c22618b18e043ff901b203653603640f2036506060c3bdd0255fd55ba6374266eaafb56eaac47d,
n 137 7 [18,16,5,13,4,14,69,986] 0x587ecb1bb80a7fe18070013f01d7f51807bb01d9f87c7877693d9218e4a2c93d9218e90623e03023ff901b29b01b207901b293a7eaadd55ba637465dd55f52eaac47d,
n 137 8 [18,16,5,13,4,14,69] 0x2ee6ee69c2053ff0df1c2f87e19a7c33777c703970073972970000e5c00bbddb0c0bb9876180a7f826eeb69031be31da5c2f278c75b18e6eed2e072e00e72e38e1cb80a7f84c0c6fbd820e6bdec26029fe080bbaec5dc9dc1773770bddf9023fe0696e17b7c0c18b7819bba5b81cb8039cb839df9b0e5c053fc1023ff909800623e02eebb1770743e060bb80c6f92c08ffc1920f4be0c96031be49bb87fefe812afab5170bd9f560c33eacddd45c0e5c01ce5c1eafb1872e029fe330255e65c107bde65c66029fe080bbaec5dc1defd582ee031be4812afe9ec0030ef00ddc230791aa023fe03,
n 137 6 [18,16,5,13,985,4,14] 0xce258e5300f1070ccc03aee38666fce6a5164998b724f64863a40e235c06c81d406a80d949d38056fc7a2ce66eaadd55f52eaac47d,
n 137 7 [984,18,16,5,13,4,14] 0xcd97c7171b2ccd1694bddc57652ed4406bfe01a719806c3e8843c5a624b8decccf6e349992db18ed0c76da4d031f79b8a6c7dc0e20319e78d91981b8f22b03680c579340c970694192c0c900d87ca5c43a3d29700d7fdc6b633ef1ba6d595aacde8aeac9ebdba4d59efaa918188d5000016ccce5dc62d9775d821c2f8faecbb9ab67b02d80d3821cd3b20870227,
n 137 7 [669,18,16,5,13,4,14] 0xc365f180771b2c003afecb03afe00ed6580987c034ee348e3c5807458e3a40392c31a73db0c0987c96d8c76863b6d26803afe00e0073f360600e0130fb0c017cbf22b03680c579340c970694192c0c9eb2d8c0398d97d0070130f8069f0dd36acad566f457564f5edd26acf7d548c0c46af40600ebf8072db2cbb803adb8c43e19cbb8d6d860069c003fcb67b00d380cd3b21a75b31887751398d6dd,
n 137 8 [18,16,5,13,4,14,354] 0x3e3800072e03e38007f85f5f6800d38bb81cbb2ce5ca5c3971f1c0069dc6001feb693cef6d2eb6f6b6f679d2d2e072ecb3975b8b0e5c7c70d3bdbe3b8c7c700e1f6d9e718e6ad8c76d8070f9a001fea6e34e96e00cbf8d3a5b81cbb2ce5cd3cd872e0f8ee300065fc0387c56069c0c5601c3e68070792cb6496c9601c1e48007f85f4fe800d3a8b81cb94b9cbb2c3971f1c0069dc601c3e6add58ac1ddfd59a01c3e2b00e0f256fa7b0008ebc0ca3d55b23018d3aa0651e03,
n 137 9 [18,16,5,13,4,14] 0x39765fc7e3442eb7f1b2ce5d13970072ef76885d5fbb00739745f1d865de8c10ba9f46c37c704e5cd7a5e2d10ba7f166b39745f1c27a5dec1104bef6137c7045ddb7a5c639a174bc63b6c5dcd39729cb79b442e8fcd94ce5d17c7065be426029b8bb8ae5b819a1743c0c562ee6b4b92e5bc192173fe0c96d2e49cba345d8ca61767d8d139729be38ce8b997042fc799719d17e822ee6d17ab1585f7fab345dc56d2e4d17e9ec04a74b7568b9180c2fb791aa96e03,
n 138 6 [11,6,15,12,1255,7,17] 0xc72d16b8b5844c22658fd8a15270d9dc5ac767b3b7b1d9ec765ac435c35157caa0ae545706e76d6fd538ba1337486e90fa86e90c47d
]
def nb50 : Array Node := #[
n 138 7 [956,11,6,15,12,7,17] 0xb2f8e2e3658512beece2b37d9622badcc273759413b35c5c5166b3b88ec26f613d84cec17b0d9d94761b7b16a530af105729d510ae0d44d5042b84ea93010b78175140b0ae3b02ea3bea28dd4c8dd1ea9ba3303107858cfa1745d31b698bd0d820e3b0637eaa4615c46af415c059ac2d1002c261608165dc501e1e1b0e45e29770d98dc0085bc016000107,
n 138 7 [140,11,6,15,12,7,17] 0x165f1c5c6cb0a236fbb38acdf63710dbad038481dd6360a4d7171459ad312426f613d84d21243677663b0da567529809f7c1635ea88583513541013ef80043e1b02ea36a92c04fbe05d492344063be16891a988c661dc20ee3323040021f1b21831df43230da192467623250cec86a918a711aa8614e02df61688016130b040058839203c3c778dc9001ef977a80fe7853800043e027de4300021f,
n 138 6 [350,6,343,15,12,7,17] 0x18963963f628549d316b2422dc91da6263fb089844c0acbca36037de93b02f10d7080b89c99515d2d274ec91c5ac4611311b4c8f4c46904e46e8000f11817,
n 138 7 [11,6,343,15,12,89,7,17] 0x31cb35c5ae22611308dc7ec361eb1b14ee2d63b0899d923676003be3f71fb089844c2c03c3d05c6c338d8373b06e775886b85513a80787aa3619c6c1b9d8373b648d4e2230a7383b3f11b47236991e988f4dda91817,
n 138 8 [11,6,343,15,12,7,17] 0x51bc13f1b2c13851005a20b7d8002c105bac0016882cd6000b041613027040087c3641cec50653e761b0021f1409d105bec168813bec09c10584c16081384c02c2ec786c02cbb86c02c2ebf8ec058838ec165317dc0b1ae2fb82c10bef5042fbd5262fb80b0bef5258bee01752401a391a21a382d1068e46330d1c1633068e4628347d3141a3e9920d1c8c91071d800bee02c5f7,
n 138 6 [6,87,72,89,7,17] 0x2cbe38b8d9614415df739ad31242645c222e13483d451ba991ba3d29841714719f410018dc15dd13a276a60407e330ee10649f199d825dc93b3470000c9e7620e000c9f929cdc53653ca3360e44d9066c279258a7485392f2964475eaa23cf5901dafa9daa03b5f90203f,
n 138 5 [6,87,72,7,57,85] 0x92b5a4257305216e1b2f53d317e84cfa5437471da48613343ea180077c99515d2d274ebae2ae47d0000fd34300dbf,
n 138 6 [6,87,12,72,7,17,57] 0x22148b705ac0013d3d317ea33ba133e953b9c56b04a9e28549c363b490d1643099a1f4868b21c5a5a52d94de575c55c8fa0001f265457d34300dbf,
n 138 6 [6,15,87,72,7,17,85] 0x884ae60fd8015786cae91bba133e9486ddc0adbd1390c26687d21d9a5b9c9fb04a9e4842dfa93171dc9964d94de575c55c8fa0001fa68601b7e9693a7,
n 138 7 [6,15,87,12,72,7,17] 0x597c7171b2c28f5146ea646e8f4a6105c51c67d04afb00327828ef7d9622badcc273759410347057744e8a1a990c661dc20ee334304bbba8692e000193d8dc86280193d26b005a78281f35a62484c8b8445c26904000637171b80b4f0531e9140d1f2539b8a6ca79466c1c89b20cd84f223af5511e7aca4c539429d2792b2d3aa1aad3ca1b24b0ae905725e49,
n 138 6 [340,11,6,15,352,7,17] 0xc72dd5e2a71089844d316b2422dc925a54e2a7104e5f089b29694b4f54e2e84cdd11f52e90c47d93538a4c26604f262a4ed32715d2629fa87d43,
n 138 7 [11,6,15,87,12,352,7,17] 0x18e594e2a71089844e4e3f6930b038b1538a99984cc2ddc1684e0ebfe4cbba62d64845b924b264c33a47629e2a629c226113664c53c5714ec6e14e94b4f54e2e84cdd11ba19e4fa434f58bf447d,
n 138 7 [11,6,87,12,89,7,17] 0xb2f8e2e3658510577dce6b4c4909917088b84d208dbef13c589df63710dbac00c9e51dd6360824b82bba2744ed4c763300a5e10052f199d825dc93b3470000c9ec6e3b0d80193f2539b8a6ca79466c1c89b20cd84f24b14e90a725e52c8338a71b0a7067c8db206f53b540df23bea28dd4c8dd1ea9ba3300af794719f4100018dc378dc0af78298fe86c24bbaa91e446af59,
n 138 6 [161,6,87,12,7,17,57] 0x110a45b82d60009e50d8ab3142a4e037de921a2c8614e72a180077a5a52d94de575c55e4ca8afa68601b7ec5dd46774226e946fb16ea1f447d,
n 138 6 [11,6,12,371,7,17,57] 0x22148b705ac0013cf695a78b7473309984a93b1589c50a93acd2d296ca6f2bae2af95592a2ba5d21a33ba133eb1ba437447d,
n 138 6 [340,11,6,12,7,17,57] 0x442916e0b5800279da4ed20d4bdac0527fac2c0e9694b653795d7157c853e52e90d19dd099ba437447d49da4edae2dd1ccc266116b9ae7a87d43
]
def nb51 : Array Node := #[
n 138 6 [11,6,87,12,7,57,85] 0x116b485d60a42dc5fb4babf587ac2d716e8e3b4fd9984cc20293e001df90a765274ebae2af90a7655cf519fa9e98bf4267d023ef04a9fd437447d,
n 138 6 [137,11,6,87,12,7,17] 0x2d60009e56bfb142009fe77f6d63b0999d94771794de575c55e4ca8ae0dcedadfa8cee84cdddce5ea1ba23ea2d64842dc36f649da52ce9fa9317,
n 138 7 [11,6,87,12,7,17,57] 0x24b8445c4d2131170920023fb5b8ca3f184d650757e51b486db9ca48008fed6b30521f6656b15d6e6139baca085931668e0008fe15dd166b0047f058ce2c28b19858316283acf598264f162d67925cda5364bca5935cd9079b00762f9b07226c833613ca4c539429d2792b20bac5aa08e7f94583adf27ad1dd240189e0023fb5a3380c4f46fd6b746600c4f28e33e85d140189e0a07c5e86c24bbaa91e446af59,
n 138 7 [11,6,15,12,371,7,17] 0xb2f8e2e365851057744e88594c20b8a38cc2c12bef13c589df6588aeb7309cdd618decca7ce935802d3c13279ad31242645c222e1348205770d9d94761b48b929cdc53653ca3360e44d9066c27905818dc13b29314e50a749e4ac92c2ba415c97927a8a375323747aa6e8cc3b841dc67d04082e2a18d90c5e86d0c9e9dba4a18efaa91e446af59,
n 138 7 [340,11,6,15,12,7,17] 0x165f1c5c6cb0a20d4bdf767159becc6f66eb40e120775d98293580d43c1d679ad31242645c222e1348200327d98ec1a879da567929cdc53653ca3360e44d9066c2600327d985383aff14f9b3649615d20ae4bc93d451ba991ba3d5374661dc20ee33e8200327d990c1d57a1f566864f4edd250c77d548f22357ac82bba27442d4c163328e1147198582c6e50bb30838f4815378ec00193c13aa16c98dc13b25dfa041fe4300064f,
n 138 6 [484,11,6,15,7,17] 0x2cbe38b8d9614526b8b8a2cd698921322e111709a581f23ef3714d8fbe519b607c89b2c0f3613c92c2ba415c97927a8b1b598d1eb5ba330ee107719f424327a76e92863beaa47911abd64a8d9fdacd12fd8a337309cc66508a48d9d86c929d8aac9e526a9721b74a862ba3643,
n 138 7 [11,6,15,12,7,17,598] 0xaee1147330b198213f842c165f1c5c6cb0a244e173bca2ee44e544e2ee0023fc56689eccb115d6e6139bac227019df485926b8b8a2cd698921322e111709a42486c0077e89c3691727cf504ea9f3e413b23ef3714d8fbe519b07226c833613ca4c539429d2792b24b0ae905725e4944e02d5fd0b751636b31a3d6b746611c208e33e85d140189e89c5e8d98c9ec5ba4b1a2faa91e446af59,
n 138 7 [575,11,6,15,12,7,17] 0x24cfc6a6e3267094cafbb35359becaa62badcc273758002bb921322e111709a42486c08f1f5dc369172539bfb4d94f2fb9b07226c833613ca4c539429d2792b24b0ae905725e490011fca6089dd1984708238cfa174502ed7d7717a366327b16e92c68beaa47911abd64113816a78cca38451c6616097716bbacebb8a5dd66169019df4580047f027542f27cea827642fa02d5e6300047f,
n 138 7 [11,6,15,87,12,7,17,85] 0x442eb07ec00abc5fbb3eafd61eb6376e7377fb44ff6661330e27b3c4f6696e727ec148792116e4d9e2748ef214eca6f2bae2af90a765565274fd237748ddd099bb660a3bfa434f58bf447d,
n 138 8 [11,6,15,87,12,7,17] 0x8fecb20fc68947e3658023fa2008fefbc6f668841efb37d8023fa220eeb1470451dd620e08023fa204bbc2ef794f1b8297f44011fca620e331470451c6620e0803278b8dc2eefacf1b8296f140193d66008fe6b092e0e97cd6125d213092e45c26125d21b092e0e9bc3600c9e2868e0008fe5320f368800303e41e6c120f909907c8241e6c2600c9e9320e29c5074fe29d2600c9e28097785e483d57dd8dc2ea41f2bee092e4a4b92c49768fd441a3a37441a3f4661a38a38cc1a3f45068e0ea3c50064f0d800839200d1faa834723540a53d9,
n 138 5 [6,72,89,7,83,57] 0x407f143084c119a192765432ba3942a4e7636019beea186c2663650db18373b6b7d34300dbf5d7157932a2b8671b5e7,
n 138 6 [6,15,72,89,7,17,83] 0x2984660c4b1d0c5003df8ee7142a4eea186cc61b0998d9436c67644e3b88248f1d844cec91b3b00cdfd3559886baeb8abc99515c338daf38373b6b7,
n 138 6 [6,15,12,72,7,83,57] 0x14e2861098233438b1800bfba86d6661330963b9ca862b5942a4e1b25ad0dd1c4c226101c3f46e8b28248f2e621afa68601b7ebae2af95592c9b20af9,
n 138 6 [6,15,72,7,83,85] 0x2ee2a19a38000e784e7d65759cc25041dccd0c660ee121858ac668e0000cbd8c5dc000cbd8c6611c20bc5e336304aee06e714aee022721a426f613d84d20bd811f7a58c9023ef7b05e1fca4c539429d2792b2d3aa1aad3c90e6c1c89b20cd84f20bab1aa0bcb1b24b0ae905725e49,
n 138 7 [6,15,12,72,7,17,83] 0x347083b99a18cc1dc2860b2f8e2e3658510b21b18bb80019780044ec63308e104719b18289c8652ee290c0039e00197a200cbd13829af2c4575b984e6eb282068e577011390c0032f8a2c14cfc5a62484dec27b09a417b2374b19246ef66300073ca3b051be769172d3aa1aad3ca1b23ef3714d8fbe519b07226c833613c82eac6a82f2c6ca4c539429d2792b24b0ae905725e49,
n 138 6 [353,11,6,369,12,7,17] 0x312c72c7ec50a93bdc54dec27b065df265932a9c54e209d1e2af265932b3d538ba1337487d43748623ea5a9c496133258d952c13a592e9c9615d0c97d
]
def nb52 : Array Node := #[
n 138 7 [11,6,15,369,12,72,7,17] 0xc72d1538a99984cc258fd8a15270da9c54e21029bf0295e1641c2c83c9964ca9716b2584b9c23af92c83a581ba592a71538844c20ae09c2c15cb265652c2bba74353890c26686e950c06afa1b4c860dd2c86d343,
n 138 7 [11,6,15,12,72,1186,7,17] 0xc72d1029df0065e113089c54e2a6661330809f7963f628549c0c77c19d316b24216ef649ec93d8ed35886b85513642c061fe4ca8ae9693a74353890c26686027de232a18021f49da486d343,
n 138 7 [11,6,15,12,72,7,533,17] 0x14e2a710c72c2138a9c409c109fc09c26612c7ec5498a73286d316b2496484b9dec93d8ed398a9e5361c957caac964ca9694b4a1a9c486d32184cd0dd2a181d0f49da486d343,
n 138 6 [11,6,72,89,7,17,57] 0x4421305ac0013c93b151628549cec6c0337c6d89c361331b286e2c1ba6d94de575c55e4ca8ae19c6d79c080fd1390dac124790c26686521c5f486d343,
n 138 7 [11,6,15,72,89,7,17] 0x165f1c5c6cb0a20aefb9cd6588a137309cc265046d1c4ea6c4e88d94c20b8a38cc6c220e28d9a38005a79d9ac0169e09e3cd67711d84c029784014bc2676085dc00001e1f929cdc53653ca3360e44d9066c279498a72853a4f256419ea36a833e46d90370ae760ae06f91da1a2015ef051be8a1a990c661dc20ee33003c3c54368e431402bde1770005a78ec05a7815ef0531e867643574f2d3550d9,
n 138 7 [11,6,15,12,72,371,7,17] 0x31cb454e2a6661330c54e2a66613308107f963f628549c0eabc3698b59210b77b0c6e3b4e621aebae2af95595592a2ba5a4e9d0d4e243099a18107fba54318dc86d343,
n 138 6 [11,6,15,12,7,17,1250] 0x2984660c4b1c6c50dacc50a93bda2cf68b7b055af2e71b28d972ab310d75d7157932c9b2f60337fd21ba6374266e90fa86e90c47d,
n 138 7 [353,11,6,15,12,7,17] 0x2cbe38b8d96144afbc4f16277d9622badcc273759417b35c5c5166b7b44197784dec100525f00a9bc5aee1b7b172539b8a6ca79466c1c89b20cd84f29314e50a749e45002d3dec15c23af857c9efa8a375323747aa6e8cc3b841dc67d0ba2a18d90c5e86c00b4f3d831bf5523c88d5eb216895dc3d67a216a60b199470bbb8cc2c100a9bc6cd1c52ee1b0c6ebeea85e416a827c88390cbbf45dc8641dd,
n 138 6 [11,6,15,72,7,57,85] 0x22d65095cc109843656bfbb37573309985acae8e489844c20293e001df2656b653795d7157caac82be4a436b02b6f44e43099a1f487160953c86d343,
n 138 6 [11,6,15,12,7,57,346] 0xa6890708cc109846c5598a15276b8b747244c22610149fc4e5caacc435d75c55e4cb26c82be7a433190c2668652198c8dc86d343,
n 138 6 [983,11,6,15,12,7,17] 0x18963963f628549d316b2422dc91da7310d75d7157932a2ba5a4e9c02b7e2430a73948689c06fbd24369a194dae226113086cf71699bccde5d,
n 138 7 [11,6,15,12,72,7,17,57] 0x4421305ac0013c1507d7744f5dc2dac126fb59984cc252efb9c56b053de28549c364b5c5f4713089862c838264f459413c79729b653795d7157caac964d9057ca1b4744e436b0533e43099a1ba543003de87160a07c86d343,
n 138 7 [11,6,15,72,7,17,85] 0x5dc273eb2bace612824cfc7f6e32670bec2c5b334700032f001b9ecc6681c240e33b304aee06e7140032ffb45829ef8b4fd92137b09ec26905ed89d3664b13bdacf29314e50a749e4acb63cdfda6db1f2fb9b07226c833613c82eb66a82f366c92c2ba415c97925bb8a86d1c86280947c0032f7d8032fdce0a6bd0fec86330ee107719a18205dc86480947c147792867643574f2d3550d9,
n 138 7 [11,6,15,12,72,7,982,17] 0x454e2a66712c7062a71536f7335772c7eca0bebc5335272074c5d1c14df9202d3d26616ef649ec769cc435e6d94db29b5592a2ba5a4e9d0d4e286417077430472a180ccf49da486d343,
n 138 7 [11,6,15,12,7,17,346] 0xaee114701138582cbe38b8d9614489c6ca162beece2b37d9622badcc273759412bb8089d25c0032f8a2c126fc5a62484dec27b09a424b139d9476c4e91727cf504ea9f3e413b23ef3714d8fbe519b07226c833613ca4c539429d2792b24b0ae905725e4944e03dde861643458fecc68a1fd90c661dc20ee3343098c543b3218ac6b343251b9d91b92867643574f2d3550d9,
n 138 7 [11,6,15,12,72,7,17,346] 0x5308cc1896385844e6613308330f163f628549d66f649ed164842ddec93d8ed39559886baeb8abe5564a8ae9693a76ee43fb890c26686632a1a2749da486d343
]
def nb53 : Array Node := #[
n 138 6 [11,6,15,1094,12,7,17] 0xa980027956628549dad4d13309984b665b34a9b592116e48ed27bca6f2bae2af2659365565274fd31ba13374866374c6e90c47d,
n 138 6 [356,11,6,15,12,7,360] 0x129cc5399527b24f648ed2a6c8353f9b653654574b49d3a183b90c1dd0ca43319da486d3430b534563b2f8c365b34bda5eeb9ae5d4363,
n 138 7 [356,11,6,15,12,7,17] 0x197a9b8c20cff18000cbd4d675deccaa62badcc2737594149ae2d4d166b4a992137b09ec269092c4e7651db13a45c94e6c1a9fcd8035ffcd839136419b09e52629ca14e93c95925857482b92f2480065e53044e4319877083b8cd0c263150ecc862b1acd0c946e7646e4a19d90d5d3cb4d54364113b7b8cca38451c661610594094fd6600065e41c92bb86bef24839ec13aa1793e75413b2168603dde6300032f,
n 138 7 [11,6,15,12,72,7,17,360] 0x220e5f1ac704e28e04e1067f2c1628fc65398b9699c539943693d928b24f697b24f63b4829df640c3fe53799b6536ab254574b49d3a183b90d33e590c1dd0dd2a180e1f49da486d343,
n 138 8 [11,6,15,12,72,7,17] 0x32f65814afe344208ff1b2c00cbd10032f46bb85e6f2987d6f059fe88019794c052bc675dca3821b0fca38cc052bc10032f7d81770825efb0032f44052bdd605ddcdd60295e08068e02bb8413f8b3580197a20295e130169ef60800537eaee168fdec05a7a525c3617a414b7a55dd25c05dc51770829e760bb8019794c0c3fcda20014ef80a5782061ff213082bf904052bc26aee179030ff55f70d83f50baabbafb80bb8a2ee9305dc02d3c96061fc2b921033c2b92c02d3c90032f441a38418f441a3a18cc1a387719868e000bb8034743241a383a8f2402d3c76030fea8347d354061fd9,
n 138 7 [592,11,6,15,12,7,17] 0x19b2c03c5e14733446df767159bec6d100f178051c66935c5c5166b4a200f178cc026c7921b3bb31d86d2b3c94e6e29b29e519b198a3b23300f17e419c538d853833e46d925857482b92f24a1a211d4c11d14353218cc3bf583b8cd0dd6006678d90c17d7a18470da19202faf28e4a19d90d5d3cb4d543642d1dce5344e88594c03c5e014775800a38eca39241c7609d90b14e0b64138539770470b436f70472ee43,
n 138 6 [365,6,15,12,7,364,17] 0xadf8f4ce258e0962eaf662f4a660335e945a7a48ecf648ed205e21ae47d0000f330174d9515d2d274e1de3f60be90c172783b998d83b94ed2760ee05c53817,
n 138 7 [11,6,15,12,7,364,17,85] 0x111476e7377fb4cff666dce33fb4ce6608bf767d5ecc81d6640e6691d928b1d923b3316e48ed390a7653799b6536ca6c29d949d38410f07768e1dc11c3bba661de73847077b349da4eeb9017,
n 138 6 [11,6,15,12,981,7,17] 0x19b8df6a688267c6553fb14cd49c369536b24cc2de2c9458ed394de4cd94db29b2a2ba5a4e9d0cc64307743e90cc643319da486d343,
n 138 7 [980,11,6,15,12,7,17] 0x1d5e5305f19994cafbb35359beca53036378051c66935c5a9a2cd695325c6f6667b71a4cc90d9d94761b48b929cdfda6ca797dcd8cf3c6c8ce6dc79498a72853a4f25649615d20ae4bc920075794c089d8c661df8c1dc66c7c663143b8d83b8ac61b0ee4a373b237243b9d83baa071cf04ea877641138207f998362fb8c003abcbb8bb9c361b13c52ee1b051c7651c920e3b0b6400b4d8000b,
n 138 8 [11,6,15,12,7,364,17] 0xa386c7f29828e0b2980757b2c6f7028e668868e001d5efb0199f668840dfb37d80757a20103e176fc6c0051c5dc6f70014719807579ac0a3c59ac03abd10081f77720e9497004efc839da4b837b8cc0013bf00ccf0d81473b0d806678a01d5e530b9b44001e6f0b9b0b9b04f95f70bc85e413cdafb8dee147cb7b8cc6f700ccf4982714e2858a749806678a0489e4b04e15c90b0ae4b0244f2403abd1068e11d100eaf29800dee00d1c238a0d1c3b8a0199e1b0244f24347147240913c76015dea868e0b5402bbd9,
n 138 6 [11,6,12,89,7,83,57] 0x44ee27610982330927716b8b7471308984ec6c0337c6d89c361eb1b141ba6d9572bae2af90a7646d79e2633b74cc26663237318d8248f1bae6b9,
n 138 7 [11,6,15,12,89,7,17,83] 0xa61198312c7aee44e007bf1dcf113089846d89c36c4e1b0f58d8a7644e3b882d1f1d844cec91b3b001df9559886baeb8abe429d91b5e706e76d6eec58c00bf9984ccc646e631b051be632373bae6b9,
n 138 6 [161,6,15,12,7,83,57] 0x15bf143084c1434e7286ca86286c2a4e4b5a1ba389844c23651b2e621afa68601b7ebae2af265936415f2002fed686e89844c23651b2a33c598f3379,
n 138 6 [166,11,6,15,12,7,57] 0x426fb0dc46c2c0e489844c23607a7c14c7f310d75d71570ce3619d9057ca198c861333190c6d0c8dc86d34329c7eccc2661162dadd1eb9ae5d6343,
n 138 6 [137,11,6,15,12,7,83] 0x8cdf62b5942a4e77f6d63b0899dc58ecb9572bae2af26545706e76d6ee9984cc25dce5319da33d735ca9a3f626113086c98b4721aec710017f
]
def nb54 : Array Node := #[
n 138 7 [11,6,15,12,7,83,57] 0x10745acd1c000efc2cb13884d96188228e66d63314709aca10d3ca3710db739511b086be3656b14126f946cd6575b984e6eb2820003df35c5907459ac0077e16138b0401913e2c36003bf05a3e1b8b1723ef3714d8fbe62c9aea09d535e4064be6c1c89b20cd84f29314e50a749e45000efe2c15c2c2be516105fd16368e63440189e169cc63308e104719b184c6280313c14cf8ac61b000efe2c00b3c0627a37638b31aa00c4f0b558d9,
n 138 7 [633,11,6,15,12,7,17] 0xb2f8e2e365800677e2b3aef66588aeb7309cdd6000aee3b09bd84f6133b05ec367651d86dec5c8fbcdc5363ef9466c1c89b20cd84f29314e50a749e4ac81b8573b057037c8efa8b1b598d1eb5ba3308e104719f42e8a06bdfaee2f436001df8ec18dfaa91e446af5900677dacd1d10b6b058cca385ddc6616097716bb86ebb8a5dc36089d7dd50bc82d504f91073185f569cc641dd,
n 138 6 [166,11,6,15,7,363,17] 0x6e3f637971002af0528b24764bd80a07e621ae19d54db29b49d3a198d0d8c863687d60335e93b490da68653882c6c5a4e73eb49da4eeb9ae7a7343,
n 138 7 [11,6,15,12,7,363,17,83] 0xa628e44e007bf1cb8f5913bae397d608432f39977732077317adce939d923b45923b24f648ed39559886bcdb29b6536e60313e9693a7762c6005fd8c11cc608fd6e681dccc67693bae6b9,
n 138 7 [11,6,15,12,7,83,85] 0x17747ecd1c00073c2cbeb8bad9618824ce67f6332670becb4e113beeccbbacdf6001cfb375a070903baecc12bb81b9d12bb8089df6909bd84f61348496273bb31db13a56791f714f10a71f7cc596c7afdaad8f97dcd839136419b0980039f6614e1629f366c92c2ba415c97924002270b4e631984708238cd8c100073d6689f73829af63b331928dcec8dc9633b31aa0251f0b558d9,
n 138 7 [166,11,6,15,12,7,17] 0x165f1c5c6cb00129fa21b9c36eb000e78432f758d820129fc51610d7e2d312426f613d84d2124367607a7c761b000e7e47de6e29b1f7ca3360e44d9066c27906714e3614e0cf91b649615d20ae4bc92868b1fd98d143fb218cc3b841dc6686080039e36430661e86c61b43251b9d91b92867643574f2d3550d90094ffecd1d10bfb058cca3822270b0489ca161b05771139071d827542f20b5413b25dcc61686b4e632ee43,
n 138 8 [11,6,15,12,7,17,83] 0x347003df28e10b336f722728e661616f705a74569d962d3a271b0d95e3689ca2ee89ca0b3fca89c6c5dc169d15a7085bf662d380e47bad13b98210bfdcdd60391e0801ef86c9f3b227497227052fe90077e7692e0b4e8ad38430f8b169c0723c2600efdec100062fc0073c3600efcec50863e761b001cf142f27ce09eabee008cf827cafb82d3a20008cf80e478217909827c820391e13001cf4982714e2858a749800e78a0077e4b04e15c90b0ae4b003bf24005a70068ec633068e11c660391e0800e78a0d1c20c78a0039e1b003bf241a3a372400efc7604d1ea868e0b5409a3d9,
n 138 8 [11,6,15,369,12,7,17] 0x6c3d960b4413f1b2c06c3d1005a20b7d8002c105bac06ffc101b0f2982d100e2bc06c3d101bff040beee00adf817bdc0357d260838059771406c3cd624b82cd60361e880dff84c49700056fc0357c36125c1b86c0357c517dc006c3ca62fb800715e037fe08bee0b0406ffc2601abe9317dc02c2b8a0024b80bee00b2982d10005820b1980dff8201abe286cbf430d840cf43140357c360838002cd1c125c0dd25c9624b8bee000b057,
n 138 7 [417,11,6,15,12,7,17] 0x597c7171b2c2895f6013ef0b7d9622badcc2737594149ae2e28b35a62484dec27b09a4248339d94760ce916a530151f80366785835135410b09d52629ca14e93a9552580a8fc0ba93d458d4cc68f54dd1984708238cfa08027de0ceddc5e8673193d3b749631d80a8fc00b0a701688594c00b198582058027de50270672ee29071d909c07878ec83921614e005aa00b,
n 138 6 [11,979,6,15,12,7,17] 0x18963963f628549d316b2422dc928da6b10d70d455e4ca8ae9693a78b5c5ac22611328d946d2f63b66a15d0d4e2430a739486360855e921b4d0dd,
n 138 7 [990,11,6,15,12,7,17] 0x2cbe38b8d961464df789e2c4efb938a4dd60282f0b75c982935c5c5166b4c4909bd84f61348201417a4e1386d29314e530af1057298a7442b8229c4c29c10ae260ae9314e3614e930ae1b00bafc902c5393d458d4cc68f54dd19877083b8cfa1752686364349f436864f5edd250cf606cef002c29c05a21653002c4dddc102c0282f1b027499770d800f0f07c1f0a7002c15da390c84e1c17c86d1dd,
n 138 8 [11,6,15,12,352,7,17] 0x321ecb05a209f8d960321e880c8794c16880719e0321e880f0f820b0982c101e1f0980c87bec17705bec0643d101e1f7582ee0b7580f0f822fb8002d1059ac00160809dbe00b0da3e90005a4b80bba4c5dc19c1770190f298bee001c6780f0f8217dc538203c3e130005dc02fb8a7258bee01629c900594c1688002c1058cc0161b43fa000b34701770671774982ee05d7e486cffe8ec1d3ff4902ebf1d8bee000b0a7,
n 138 8 [11,6,15,12,7,533,17] 0xa378084de03e1e880f87b2c6f70276580f87a202fb802d10277d8004e000b17706f705bddd6000b4409cd603e1e8805a9e000b49706f70400372f01d0f0d81073b0d80e878a03e1e5317dc00426f001bdc02fbe52617dc53a4c0743c50488f258bee0179240165302744002700059a3837b82dee331bdc0743c50d65e861b082be86280e8786c041c7620e4824478ec17dd95f7545f7,
n 138 6 [350,11,6,12,7,17,57] 0x110a45b82d60009e549d8ac4e28549d2d296ca6f2bae2af26545701bef49d82abf6301c3f330a7381597946eb90173b49da5ae2dd1c4c22611b28d9453e453e5d,
n 138 7 [350,11,6,15,12,7,17] 0xb2f8e2e3658512bef13c589df6588aeb7309cdd650526b019678423f35a62484c8b8445c2690921b3b28ec369172539b8a6ca79466c1c89b20cd84f29314e50a749e4ac92c2ba415c97924155fa2c6a66344155f94d8c6611c208e336304020ff0dc17158c36019678ee0b92c676635402bde0ecfd563642cd689d1dce6b0b882c2651c228e130b04020ff288386cbb8a41c765dd22ee3b20e48270a70b6401e1e09d90637,
n 138 6 [161,11,6,12,89,7,17] 0x6258e98b59210b71b6270d87ac6c5cc435d75c55d2d274e19c6d79c02b7e2430a7380df7a62d13a18101fa1b4d0cee2d63b0899dbd8ed23676019be760ddaddd
]
def nb55 : Array Node := #[
n 138 6 [137,11,6,89,7,17,57] 0x3ec21305ac0013c1aa3cec5458a152706e9b653795d7157932a2ba1ba4331ba14e72ba6311f40337c00dbdac361131b8b0d946c19c3687d43,
n 138 7 [11,6,12,89,7,17,57] 0x497080297899d84c014bc23b00147dadc651f8c26b0b1dc58bb800028fc17459ac0147c16138b0a2c261608402f1d8d9770d8ec003de0028fb580077801efc4e36d61b758007bca3bac6c10497c81bcd9da6c0df276c9ae6c83cd80354fcd839136419b09e41629e2c29c11cff316c8338a71b0a7067c86d0c23bfa1f4edd227431d800a3ed66305a3ec7d6b74661dc20ee33e84c6108fd8fb16e8264feb1a2c001ef1b218278f43e8dbaa91e446af59,
n 138 6 [595,6,15,12,7,17] 0x2cbe38b8d96100adf2beece2b37d9622badcc273759539d26b8b8a2cd698921322e111709a42486ceca3b0da4502e3ef3714d8fb81700adf9b4e702e2602e9cf361302e9314e50a749817280b92c2ba415c9605c9e9ad8e26335f62e84c3b841dc27d0ba1b43290c37d150c77d4ba3b4327a14e4605c4614fd017,
n 138 7 [11,6,15,12,7,17,594] 0x82e1777130b09bbb842c1267e36b7193384d7b9c06cfc6c2c36fbb36b59bec6dac36eb40e1207758d82037735c5fda2cd677f63b09c584014bc26760c586ceecc761b8b59e4f9c538270a73e7c82764d737f69b35e5f7360e44d9066c27906714e3614e0cf91b640dc2b9d82b81be476dce1ab3fad1dd227dce68e0028fb598f73b1f5add19877083b8cfa08003de3643dce87d0d80297e76eee7ea18efaa91e446af59,
n 138 7 [565,11,6,15,12,7,17] 0x597c7171b2c000a3f159c17b31b886dd681c240eeb1b040051f8a2e0bc59dc476138b08029784cec18b0d9dd98ec3716b3c94e6e29b29e519b07226c833613c8338a71b0a7067c8db206e15cec15c0df23bea2c6a66347aa6e8cc3b841dc67d04031af0dabba1f43601fb79dbb5dfa863beaa47911abd64373b7b84ca38451c26161058d80d9facc00051f020bf4580051f0270a70bc9f385382765a3ba89cc75ddd68e63,
n 138 8 [11,6,15,12,89,7,17] 0xa3ecb20fc68947e3658028fa200a3e6b82e1abfd101e1e0b73cd600a3e880a7784c51c1011a7c053bc10051f7d8177c4efb0051f44053bdd60bb8a3bac053bc10092e766b092e0fd7cd600a3e880a7784c4970011a7c001770125c0147ca641e6d1001663c053bc120f909907c82029de134170bc90714ebee01e1e1629c83e57dc05dc362ee0ce0bb824b8ed25c0dc4970051f440af7b194c218fb1a200a3e53014ef198a38228e33014ef0505c356fb1815efe9a380f0fe8296fea0b9a380bb86c5dc20a7a182ee092e3b497074dfd125c0f7fd502bde46c8329f23540f7fd9,
n 138 6 [484,11,6,15,7,17,57] 0x88426c0ed60009e4b5c5f47130898729b653795d7157c82be50dd2198dd09990dd2188fa50d9400dbdacaa4e66286c54997a87d43,
n 138 7 [11,6,15,12,7,17,57,598] 0x11e3d108cc10982d60009e1ac3c5003de50d8ab3142a4e033be4b5c5f4713089846ca365caaca6d94de575c55e4cb26c82be48689c0313fa6374266e8d94c6e98c47d,
n 138 6 [161,11,6,15,12,7,85] 0x175845eb0f585316b24216e0293f89d390a7caeb8abe429d949d3c486d68614e744e86056de037de921b4d0ca6d711308986cfedd5c771699bccde5d,
n 138 7 [161,11,6,15,12,7,17] 0x165f1c5c6cb000b57c5660fd3eccb115d6e6139baca0a4d7171459ad31242645c222e1348490d805fbc23bf86d22e47de6e29b1f7ca3360e44d9066c279498a72853a4f25649615d20ae4bc9200b579ac11390c661dc20ee334305138a863643151386c017ef45863721aba7969aa86c802d5f11073585c4161328e11470985825dc360a83c5dce1b2ee29074585a569d1641c904e9b0bc82d3609d90227,
n 138 7 [161,11,6,15,12,7,17,57] 0x2210982d60009e50d8ab3142a4e4b5c5f4713089846ca365ca6d94de575c55e4cb26c82be40627a2721b58417f218539ca431b438b075be4369a180fcfd25c1611308d946cb16016af9bccde5d,
n 138 6 [365,11,6,15,12,7,57] 0x42612acc50a939226113080a4fe272e621aebae2af265936415f3177efa14e702b2f2f421bff4055ffa23ea99ae3d61eb086eccb16d6e8e29f229f243,
n 138 6 [137,11,6,15,7,57,85] 0x6b2b5942573042616b2ba38ec4c2261932b5b29bcaeb8abe415f3d21f50dd2184cc86e90c47d6b286dd5c4c2261000ef0149f9bccde7a87d43,
n 138 7 [11,6,15,12,7,57,85] 0x5dcd7f692e0003de1147eb6b758133f85ac126713fb0993385f60b4e0fc3df7665dc00dbdf6001efb375a070903baecc16ee6b8b20e8b358052fcb4e0358f84e2c1005c4f0007bd66007bc00dbe2d679358a704e14e6bc82765b1e6fed36d8f97dcd839136419b098003df6614e1629f2006de00a5fc582b85857ca2fa0fcbfa86d643049be87d35a183f4f43efdba44e86fbe8cc3b841dc67d04001efb321829ef43e801b780297f16e8290fea1a2faa91e446af59,
n 138 6 [595,6,15,12,7,17,57] 0x56f84269ced60009e50d8ab31420335e4b5c5f4713089846ca36502e9b0174d8175d7157932c980b82b8174374866374226e90fa86e90c47d,
n 138 7 [11,6,15,12,7,17,57,594] 0x1fb7bec21304260b5800278bb9c007bc6d661b0f58d8105f8edae2fa389844c23766001df90a76536ca6f2bae2ae19c6c33b20af90af5ee80c4f4374866374266e90fa86e90c47d
]
def nb56 : Array Node := #[
n 138 7 [137,11,6,15,12,7,17] 0x24cfc6d6e3267000d9f9ac3738aeb7309cdd6504ecd717f68b359dfd8ec271610052f099d82000f794760dbbcee2c5c9ae6fed366bcbee6c1c89b20cd84f29314e50a749e4ac81b8573b057037c8ec01b3f6b318434f63eb5ba330ee107719f42e8a87b9c8628007bc036ef3b741d5ff50c77d548f22357ac80367ff620e6b0bfb0584ca38451c2616086e706a7f45859dad3a2cbb8ec13a6c2f20b4d82765a3ba0a83c8689dd68e43,
n 138 7 [137,11,6,15,12,7,17,57] 0x1f610982d60009e007bf738ad60fc3c50a938edae2fa389844c31650805e5ca6d94de575c55e4cb26c82be50dd2198dd099ba43ea1ba4311f40d67e92e0b08984371601b3f9bccde7a87d43,
n 138 8 [11,6,15,12,7,17,57] 0xa385ddc2c4dbdc033ef0b0b7b82d39ad69ca3f18b4e1ae7ca1ae3ca007bc6c5dc35bf8d82dcf1b003de517705a735ad383e2fb3169c069fdd628e08a3bac069fc100169c049701a7f09892e0019f7800f786c24b83f5f0d800f78a1793e704f36bee01127827cafb82d39079b000893c069fc10bc84c13e4101a7f09800f7a4c138a7142c53a4c007bc5049745a4b85857125c35b7a186cdf430189fd3470d6bfd052ffd0189e8668e0b4e6b5a70861ec62d380d3f8cc51c11471980d3f82003de280c4f430d8413f4314007bc36092e8b497074bfd125c064bd505b20b54064bd9,
n 138 7 [589,11,6,15,12,7,17] 0x19b2c03ffe1473344afb40f12077d9622badcccce6eb28cd26b8b8a2cd694401fff19802aff80485e2a0b9da45c94e6e29b29e519b198a3b23300fffe52629ca14e93c95925857482b92f24f51635331a3d29807ffc028eeb0090bc81e0b8bd40e6327a76e92c63beaa47911abd642df689d1dcefb0b4401fff3317775858ccbb9038595bdc81cbb8a0a39251c7641c904ec85d416c80147,
n 138 6 [11,1152,6,15,12,7,17] 0x19c4b1cab314cd49d316b24cc5b923b4e621ae66ca6ca8ae9693a78a9c54c133e30d96cd31698bccde66d0d4e24307743290ecd276921b4d0dd,
n 138 7 [1140,11,6,15,12,7,17] 0x23de882f8c0023df159c27b37346cdd6e7c67375d9b8d26b8b8a2cd69892e37beb3db8d3d64b139db98ed89d273c94e6e29b29e519b75e78d975cdb8c02c3f730a704e29f2e6c92c2ba415c97927a8b1a998d1e94c0ae7e0147eb74e687664339f566864f4edd250c77d548f22357ac86e7040ffeb0557f7180023de10a3eb30011ef051c928e3b20e485b2005a6d7b90d13ba1e87c86d1dd,
n 138 8 [11,6,15,12,7,363,17] 0x51c35e7a20a382d1011ef658dee051fad1002eee6fb02ee81df6023de8800dee00bb808f79ac0a3c59ac047bd10012f77720e7692e01f4f9074a4b837bbac003e9f0177398bb9473b05dc047bca617368800d77e1736173609f2bee1790bc8279b5f71bdc28f96f7758dee02ee731770b14e0bb815cf92c13857242c2b92c0ae7c9011ef44393fb194c217fb1a2023de530012f0d75fd001473471bdc0051dd602ee40e2ee7305dc051c7628e4815cf8ec0fb3d505b20b540fb3d9,
n 138 7 [365,11,6,15,12,7,17] 0x165f1c5c6cb0a257dd9c566fb2c4575b984e6eb28200f77c5160fcbe2d312426f613d84d212589ceca3b62748b91f79b8a6c7df28cd839136419b09e52629ca14e93c95925857482b92f24803ddefb044ee8cc04a3e1043c67d040343f59b7717ab3086fe4f4edd24dcfd548f22357ac803ddf11777d85c416eb1bb9b9c2c12eeb30b2ad3accbb8a41c76377373907241385385e41614e09d90227,
n 138 7 [602,11,6,15,12,7,17] 0x24cfc6d6e326709ac6df766d6b37d8db586dd681c240eeb1b04020bf7db7735a7ec909bd84f61348201927acdbb86d2b3c9ae6fed366bcbee6c1c89b20cd84f20ce29c6c29c19f236c92c2ba415c97924020bf6b31d7763eb5ba330ee107719f4100c93c36aee87d0da193d7b749433df5523c88d5eb20105fb58bbbec2dac16eb28e17777585825dd661636b4eb32ee1b0dcebee14e1790585382765a390c6ef5dc8689dd,
n 138 8 [11,6,15,12,7,17,85] 0xbb9bb947085f5b7bb73947eb0b0b7b82d3bed69c99c0005a7002ef66eb02ee81dd603abe09bb86eaf4b73a4bb7382dcf3b37749705a77dad383e2f8b169c0757c26052fdec1001ba7c05dd662eec4e0bb85e4f9c138a75f700f97c13e57dc169df6001f2f80eaf8217909827c8203abe130177598bb858a705dc052fc9609c2b921615c960297e49bb86c8feee743347dce860b3fd0cddcd1c169df6b4e10b7d8c5a701d5f19ee70ee0840df0ee3301d5f0405dd662ee104bd0c177014bf2773f476107bfa480a5f8ec0fa3d505b20b540fa3d9,
n 138 8 [11,6,15,12,7,17,360] 0x6f7000169c06f7009c0051c5dc169d96b4e4ce2d38dee00a380013a4b805d3e000b65ad39478b169c6f70a3bd8005d3e01c3e1b028e761b00e1f1409cf9c16bee00ecf813afb82d3b2c001d9f06f771809f237b8070fa4c0138a7498070f8a0197e4b004e15c960013800a39a382d3933ad3b2c5a71bdc0051dc601c3e28843f430d8411f43140387c36028e3b14724032fc760f1bea8002d9,
n 138 9 [11,6,15,12,7,17] 0x5a765ef7e34437b7f1b2d69d15a77d977b34437afd9bed69d16f775977730437a7b9badbdc15a735c978b443747c59ad69d16f709c977b0407771770dc973b1437979d86c5dc55a729df79b4403e76f706fbe4261bc7f20b7b84c5dd277dc538a1bc3c53a4c5dc549725df70ae486eff0ae4b4972569d168ec6530dddec68ad394dbdc66d1c3b821bb7c3b8cdbdc117715a3a186c3767a18a2ee1b49725a3f47617cffa4a4b8ed7dd568e46c86ebf23557dd9,
n 139 6 [61,361,71,76,78,75,188] 0x4445d216e2671c0013dabb35766899eb94362acc5398ad0010f1da409e2c03cfc4d160deff76043fe5b3000ef4f475fa8cee8a3ba1cee8d97a43,
n 139 6 [1024,61,73,71,76,78,75] 0x13fb002af6aecd133d72acc5398ad0010f4a2c911725a9dc928da7a637411dd0e7746cbd4f475d113e313e36ddb6ecb665b31da62c87d63,
n 139 7 [61,73,361,71,76,78,75] 0x4d97c7171b2c4d16803ddc57600ed89ac3a31351b0da132beece2b37d9510838051c26014a7b5e669fcca68274437c7bec60e09df60a8e41c2601075d9073413aec02b7f599a71434e91c7083840bf1c74c490988388b84c41d2014a79a41c9dd268056fe29a70da4500042fea28dfec8dd1ebec20e01471374d1cf761ce6f576015bf86cd38bd0d841c00307,
n 139 5 [919,61,73,71,78,75] 0x2712c72acc5135273b458ecf6764dc765e98dd047746ca6374ec04dbe26a8cd1b29a764a19bd
]
def nb57 : Array Node := #[
n 139 6 [61,73,71,76,78,75,1023] 0xfb137184e258e1be7cd04ed5d9a267ae36286d6629cc56800879da2c768b1d9ec76d008af26e3b2f4c6e98dd0477439dd1b298dd3b,
n 139 7 [715,61,73,71,76,78,75] 0x4d97c7171b2c4d16803ddc57600ed89ac3a31351b0da132beece2b37d9510838051c26010b7b5e669fcca69d8e3c5c51638e7711d84c41cf6131071d93b8c7694393b9db4f61b3b28ec36f62f5146ff646e8f5f610700a389ba68e7bb0e737abb01173c3669c5e86c20e060e09d10021786faf4413bec20e0147098042debb20e68275d808b9e1b34e2869c00307,
n 139 7 [61,73,71,76,1181,75] 0x28fc6fb000317c13b401c00577dd803800aefbb61800aef6b0c00aef0277d80128fb37d8069c6c0147004a3c002bbcd00aef34fe6005778138e381478b1c70272c70213f0990749074851d241cec839d8005779a015de4ee005778009478a0251e1b004a3c09cb1c02178477d8018be04efb00b67c0002bbd76015de68015de00251e1b0128f140128f01471d8a39220e3b,
n 139 5 [171,313,61,73,71,75] 0xab32bdc4e3bdb946cb5663558d95561cf5604eff1346ca6bd9176f4dab1389c77e728d9491cf5639df9dc6d,
n 139 6 [171,61,73,71,76,75,99] 0x1578409f3413b576d1b1436b315a0021ef622ef6e8b7b7681c878d946caec58c0167b6eda631b28d9177b22ec626e309b8c26c368d946ca909b1a3713,
n 139 6 [61,73,71,76,78,99,188] 0xfb8907cb132c71338e0009ed5db4e39a09da267ae50d946c50d9cc56800879271e2c03cfc4d1604ed021ff1b28d962630085fd3189812ef8190fb4c63651b01c3f467,
n 139 6 [395,61,73,71,76,78,75] 0x4e258ed5d9a267ae5598a7315a0021e77138e3b3d8eda0115e4dc765e98dd0477439dd1b298dd3b7dc409c51c4da9dda9dca3651b2486c7d,
n 139 6 [313,61,73,71,78,75] 0x1365f1c5c6cb1344a01cdf671598073795100c4fc4ce60847dccafce91c78b8a2c71d3125f9dec204f9edf9c0c4fc90d9d94761b48b568b180731a356034be0189fbf381befeac4d5628044f1b0044f16ac6d5648e73b0e726ac76d46ec03aed1680735c74626a371b5f9c0211f0d8211f15a366929dcec9dc969daecc6dab34c776ab,
n 139 6 [313,61,73,71,78,75,99] 0x34be26e37e789638d8a1b598a26a4e7648ed1697b716e48ed2ab8b1802cf6313025df28d946d27693b013aecd519a3651b49da4ed8cdbb,
n 139 7 [61,73,71,76,78,75,99] 0x85e2602dde000000317c36a78270da7e04e6827680276dda204f76d89ac3a31351b0da131b00bbe36534e2805df28da5b804f159805dfb32a20114f899cc02efb9942601347b5e60177fcca69d86ddf3b490724c1cec41c0278a2c202fc5a62484dec20379ec260453e493b8c7694393ba5a486ceca3b0da45000fa7a2c6010bd8c004e130062fb184c0268f5d827358d76002ef86c02ef8ac63663251b9d91b92c63b,
n 139 6 [61,73,698,71,76,78,75] 0x4fec0013dabb344cf5cab314e62b40043ce3fda22628e04f76dbb2d996cc1b5bce39222e4b53b9251b48efa637411dd0e7746cbd4374c7d1d7,
n 139 6 [593,171,61,73,71,76,75] 0x1b7604efe5598ad0010f7b45bdbb40e43c6ca3651aec7f6dbb698c6ca3645dec8bb1800279c709b0da3651b2a426c68dc4cb1db76dbb28d946c8bbd9177be8838986d7f13,
n 139 7 [593,61,73,71,76,78,75] 0x9933f1fdb8c99c4df6d007bbfb5d803b7ecd61d189a8d86d0995f76601d66fb28038080fe26730323ee650980595ed798191ff329a91c78bfb458e3a7ec909bd8339f3d84c101fc927718ed2872774b490d9d94761b48a0138042f630013898238042f08ec61300b2bd7609cd635d80323e1b0323e2b18d98c946e7646e4b18ec138042f880016ef04e010bc0317c2601657aec139a02700647c360647c534e1b20e48010bc3dff920042f0027,
n 139 6 [61,1021,73,71,76,75] 0xd0013fbb8aec004fda58e5002afb38acc00abca58e036c7b5e669fcca6a471e2e28b1c74c4927718ed0c72774b490d8052f28029786d2289963f1fdb8cb1c4fec266e1ddb0cd135d80803eb334e289acc139226f6132413bdbf4b1d1bfd91b963f7edd3473dd8739bd5d80803e1b34e2f436083bdba480107,
n 139 7 [171,61,73,71,76,75] 0x2768009f800d8fbb0013f00363c09c00abc00867d98015780219e001b1e6806c79a7f300363c09c71c083c58e38139638006c79a01b1e4ee006c78008678a0219e1b00433c09cb1c19cfb1801578406f632c7027002af000d8f5d806c79a006c780086786c0433c500433c041dedc41c45c083898e38107e31c700a7fc00363cd00d8f27700363c00433c5010cf0d80219e00000f907137408386d9f74107,
n 139 6 [1020,61,73,71,76,78,75] 0x9c4b1dabb344cf5cab314e62b40043d28b2445c96a7724a36900adf890c1dc86ab43290c6ce9d286fb38f1131470276ddb46ca3651dc5a5d
]
def nb58 : Array Node := #[
n 139 7 [61,73,71,76,78,75,188] 0x191c0000009bfb413b409d7609eec0271c70192f5d8e380c979ac3a31351b0da1329a728d386cd38d869c02738eb334f6651c700edf8051c2600c97b5e669fcca68007d3c71c020e131074584c03b7e00c979a09c9de2cd00c1bc534e1b8b150c36d7a1f40217ba60e86010bd0c02738e63080bec7d1c700edf8051c4dd36aeed566f6edd150c6c862f436083c5ba102ffa868b,
n 139 8 [61,73,71,76,78,75] 0x8fc13b401c2fbdd8038bee00003e130001f6180003e04efb096f66fb12dc00007c260003f2ddcc0001f05f7357de5bf98bee04e38e41e2d10dc1f1638e04e880000f86dff7b0001f0980003e0bee6afb93b8bee096e2a5b86c4b70274436f7b1bec3a0fb1a204efb00001f098a386d2f0ee05b3e1305f75dafb9a2fb825b86d2dc512dc41c90db9fd1d86dbfe9220e3b,
n 140 6 [74,190,77,70,79,68,102] 0x2984660c4b1cacdd36aecd09ebe98a79cab314e62b46dc87a610e6308704731ddb4c766563d3a806dfd621ae154f395b53de4ca8ae03,
n 140 6 [66,190,77,70,79,68,306] 0x1154120e11ae51c2d159abb3427ae5498ab314e62b46dc0750879b36708004fa6eeda9bb32cdd74c036fc0613c6bb4c266d32b6e995a76643,
n 140 6 [707,66,74,77,70,79,68] 0xfd80157b576684f5cab314e62b46dea9ba8554db53de4ca8afa6636984cda656dd32b4cc7a601b7e88551c43b6edb765b32d980eb3643d363,
n 140 7 [66,74,190,77,70,79,68] 0x5961070a38516803ddc57600e041db460883d1b412beece2b37d9622badcc27375941007efcd20e12e53443a21b8bdf721d110efb054720e08041d7641cd0838045feb33ce288759d4a610707f5e53041c11075410f3803f7e690715d4d008bfc53ce93a8a00591fa68879c1fdfa3a65300271f20e33d30401fbf15907374c560117fd9b4c50117f8010701e7,
n 140 5 [183,331,66,74,70,68] 0x6c409dff313eecb4dbb50cc64336ed21b4d0dd5e229b768a932d58a86189f760769b7680f4d0f4d0e4cb265,
n 140 6 [183,66,74,77,70,68,102] 0x532b3456bb683f8f14f395662b46df2ab313eecb4adb26593290e2c6005fda56d2b2d994c79ae42330627dc1695b64cb2650304661,
n 140 6 [395,66,74,77,70,79,68] 0x6258ed5d9a13d72acc5398ad1b7038a980d903c80db265932e998da61336995b74cad331b4c0e2a711070785f0b4ada565932c9aa4363d3,
n 140 6 [331,66,74,70,79,68] 0xb2c3ce07b6f0a2d00e6fbb8aec039bda883ce15181e9fa36b03818fbcdc5363ee07101b03e41fc7b2c0e1e7c8db81b40636f9350d163fb31a287f64319877083b8cd0c2433402279b70044f350cdb90d5d30369aa86032a367f6b344bf628cdcc273199581c01e9f1b703d3e694db8aac981a4d5281accc654314c76643,
n 140 6 [331,66,74,70,79,68,102] 0x417c23360789639b7346dd76684f5c0d501c46b80d903019cf4f721c58c00bf9984cc2d36ed36f503a81887156655273314dbb4549958c5b3,
n 140 7 [66,74,77,70,79,68,102] 0x591e103fdf00041bc165879c020de144ac01df95b4839a00efda5692ed0077edbb8aec01dfddb51079c2a30077f46d04372f9e70dc9e510e29e7280837ca79cb671599e7b32c4575b984e6eb282001df9a00efc25ca68186e3f03a9075521c0c8380c7de6e29b1f703880c1c83f9f6410f3e45606d018af2681a4c5394b5d2606280006fd100f38cc238411c66c6080077e2b0077e6b18ac020df599e7158eccc6a879c1fdfaac603,
n 140 6 [66,74,1019,77,70,79,68] 0x312c76aecd09eb956629cc568dba9c54e21147107695b64cb265534dc420013e9b695b64cb265018056fc48613321aad0ca4355b4c86d343,
n 140 6 [183,582,66,74,77,70,68] 0x6aeda5598ad1b7cc4fbb2d2b6c9964cb19e24355a19486ab69a194eedb76db32d994004fe4004fe4c6189f705a56d932c99407a687a609070e53e1,
n 140 7 [582,66,74,77,70,79,68] 0x1bf4443b2c010f15d817efbb6a20f3854605fbe8da084396cd1087b32c4575b984e6eb28200bf79a05fbc25ca6818fbcdc5363ee071018390801ec82003afc8ac0da0315e4d03498a7296ba4c079c43a20037e4319877083b8cd0c24336acad566a18aeac543b3218b56b343574c0da6aa180c006fd4c001fef9e710e020de0802fde6817ef5d821c054af1443acc438a41d36001bf0fd9e9b000df9e710ec6087,
n 140 6 [66,74,77,70,68,788] 0x41da41da561159072b684d20edbb535d907bb694caeb930a4dd6508ad8f66a6b36c7294c0635f348384b94dc8220e9b0441d929883a6ca60838ac02dfb4016fc5796b29314e50a749e454319e985a63343090c7dd8d4cc63ee86a64336acad566a18aeac543b3218b56b343574f2d3550d9
]
def nb59 : Array Node := #[
n 140 7 [183,66,74,77,70,68] 0x83b4004fc00717dd8009f801c5e69ca0055e00463ecc00abc0118f000e2f34038bc25c083e4a6041c004f94c107000e2f34038bc56007178008c78a0231e9300463c2007a19639e7632983f9f632c73ce8653000e2f15807179a007178008c7acc0463c500463c041d91075408384a6041c373f94c107000e2f34038bc56007178008c78a0231e9300463c7170006afc08399b4c01abf,
n 140 6 [1080,66,74,77,70,79,68] 0x312c76aecd09eb956629cc568dbd621ae15536d4f7932a2b8056fc48613321aad0ca43ab0196faa1a9c54e213309995b4adb665b3280e6ead3,
n 140 7 [66,74,77,70,79,68,306] 0x64704838404b9e120e1012e7851c253690768838ac83958839a41db76a6bb20f76d29804b9e0883d1b4129a72c9887499a793288715b1ecd4d66d8e55315d6e6139baca0806cbe690709729a0001bf298041c11070009f0404b9e01b2f9a41c5736680447e29a749cd8a861a77d0c090e79c863eec6a6631f74353218cc3b841dc66861219b5656ab350c57562a1d990c5ab59820f36d307f5fa6869b,
n 140 5 [1018,66,74,70,79,68] 0x6258ed5d9a13d70388d701b2060339e9ee86632184cc866dda4369a1954e255273314dbb454996ac543,
n 140 6 [66,1017,74,77,70,79,68] 0x312c76aecd09eb956629cc568db81c46b80d903019cf4f7932a2bc54e2a6661330b4ada5650ccfe510f503a81c4c6a6661330b4ada565b3298c0ea0643,
n 140 7 [1051,66,74,77,70,79,68] 0x21c0471e1470043a9aec83ddb4a6011c78220f46d04ad8f66a6b36c72a98aeb7309cdd6504040af348384b808388729800df80c1107641011c7e45606d018af2681a4c5394b5d26062a18fbb1a998c7dd0d4c86330ee107719a184866d595aacd4315d58a87664316ad6686ae981b4d54301800dfc4008e3c028e080815e69075d821c031bf1443acc438a41c43cd8438164798c0037e1ad3cc6001bf,
n 140 7 [66,74,77,70,68,1016] 0x38b8051da0065f851e8c0065fb4004fc0065fdd8009f80a3bac00707b9bac007079400abc00707d980157801c1e00197e68065f84b80197e0075e0907c907c851f20075e41c0c006fca38181479b28f360037e58e00197e68065f8ac00cbf000e0f140383d2600707801d78cc000106f001bf2c73cec60055e00837800df8015780065f8ac032fcd0032fc00383d6601c1e2801c1e20ea9e7d3018a3aa20e03,
n 140 8 [66,74,77,70,79,68] 0x51c2cb0e2e19b7d9638bc9768038497bb007125c1c5c171792f4638be972bec34bd9bec697071705c5dd638b824b9a92e12e24b866cf03299079b44335fcd94c8381a20e2e19abf2e2e08e2e092e6a4b8ac497069715a5d2634b8669f4344f3b194c30c7b1a279d0ca60009379e70ee33042bf04125c5692e6892e0d2eb36971469710754f3e980c3347e9aa20e03,
n 141 6 [97,122,131,1015,123,108] 0x1ac3a30a8d86d04aeb7309cdd6508a12fe6d7984b94d3b09bd84f6133b08edb631da50edb3b69ec367651d86dec50307226c820613c8ac0da0315e4d03498a7296ba4c0ca03037833b4181b818ed0c661dc20ee3343090cdab2b559a862bab150c6c86280035390d5d30369aa8603,
n 141 7 [827,97,122,131,186,123,108] 0x358746151b0da095d6e6139baca11425fcdaf309729a76137b09ec267611db6c63b4a1db676d3d86ceca3b0dbd8a060e44d9040c2791581b4062bc9a069314e52d74981940606f067683037031da18cc3b841dc66861219b5656ab350c57562a18d90c5001a9d0d5d30369aa86030b10e16001e2fc07e7e002003c066ff1421c30e78001bf4859d80fa788704e0037e0b10e16091fa1643,
n 141 6 [1002,97,122,131,123,108] 0x6b0e8c2a361b581d21322e111709a424b6d43b4a1db69340d81f226cb038184f236e06d018dbe4d0325c1a5064b0327a330ee107719f42e9a39cdb8739bd36e4327a76e92863beaa46062357a0328cdcc2731994229be66dde6694db8a48d9d86c929d8a83930349a0ca061b74a862ba3643,
n 141 7 [97,122,131,590,186,123,108] 0x6b0e8c2a361b412badcc27375942284bf9b5e612e5342ccc06dfc10004de0b6811e78ac00affc438ad4e16b7f538a02c5f484c8b8445c269040002bff00b17c5d4e1b1a9c0563d27ee060e44d9040c2791581b4062bc9a069314e52d7498194060b03538270192e0d283258192000026f74d1ce561ce6f4560162f86f538bd0d8006fc006a7eaa46062357a03,
n 141 7 [1230,97,122,131,186,123,108] 0xd61d18546c3682575b984e6eb2845097f36bcc25ca69d84dec27b099d8476db18ed2876d9db4f61b3b28ec36f6281839136410309e45606d018af2681a4c5394b5d260650181bc19da0c0dc0c76000158f74d1ce561ce6f45601c0f86d238bd0d88748e00b3c1a9faa918188d5e80c2c66000563c008f3c15ff9a162b00e07c3691c510e1b0d4e03e9ea858182d504e030001bf,
n 141 7 [1013,97,122,131,186,123,108] 0x358746151b0da095d6e6139baca11425fcdaf309729a909917088b84d208000915e01c778a21c369140c1c89b208184f22b03680c579340d2629ca5ae9303280c970694192c0c94319877083b8cd0c24336acad566a18aeac5431b218a043a470059e21c9001bf21aba606d3550c060036fe009bc2616105b6c0024578071de28870d8001bf3b0b480fa7a0c006fc168304e0306a7,
n 141 8 [97,122,131,186,123,108] 0x95c1257618012b824aeeb095c169cd5a7097169c095c125709813820000165f81cb8a72e1b0e5c13818209f21304f904138184c169cd5a7158b4e072e29cba4c3970b032582783242e0c9609c0c90000fdc169c56b4e68b4e072e1b397143970fc7e8648666fe8ec3387f490eb3e863b02754160305aa04e03,
n 142 8 [3,80,0,91,1,2,9,8,59] 0x14c23306258e56691b576684f5c6c5232acc5398ad1b7699182cf3800bf9984cc2d2b69596ccb664690672f4c56c908b725bb64946d23b748c83c51b80167844c226dbb691b8d946d8c8dc13a51ba3391d40003eb10d70aa2656d4f7932a2b85aa09d2d274e03
]
def nb60 : Array Node := #[
n 142 8 [10,80,0,91,1,2,9,8,130] 0x22a82137185a2b3576684f5ca93156629cc568dbd40513c09d4c6ba99984cc2d2b69596ccb669259235dac908b725bb64946d23b01d4009be6cd9c2261136ddb5363654d82ba6c15e6ea460001e46a635c461331195b44636523d301317dd,
n 142 8 [334,10,3,0,91,1,2,9,8] 0xfd80027b576684f5cab314e62b46dce3fd9c7fb3309985a56d2b2d996cd3f671c908b725bb64946d23baa6ea1544cada9ef265934daa9b49d39191b88c266232b688c6ca46d3491c67a9180007a2113089b6edb7651b28d85bfb827496c8380eb36e91a37,
n 142 9 [10,3,80,0,91,1,2,9,8] 0x2cbe38b8d96145a00f7715d803b626b0e8c2a361b412beece2b37d9622badcc27375942284bf9b5e612e5342d10f3801afc2ca600095eb6330b0434715801afc2c56b62adacd6c55b59a4d61e716d31242645c222e134821a39a2da4d001afc55b0d800d7e000de9447d4e88424f7d8181f4753bec1e709ad822d868ebb68e69075d800d7e1b5b14006bf008df00fee0001afc3cf5299fdc16ff94ea885b135413fbd4567f768e2bab55499fdd6d260035f82c0b67f7a92c05b240d1c8d11a38314f448ca600095eb63323088cd16da39a462b001afc36b62800d7e011be000035f807f70347,
n 142 9 [3,80,0,1,2,9,168,8] 0x165305a2d0e53000317c16cb6874401a1c01c00677dd803800cef2b0b2b0019ded0b68016d0033bc0ba30033bc016882df6d0e8ad8db4d6ca235b2b4d6c6c460000f800a3a738006779a019de12e000b44166b016b676235b4b4d6d2235b3b6980000fa73851c5b8002cd00cef6d8019de0693e1b5b3b156cec36b6915a1d105bec168b43bec687000005bc68702c3b8002de0000f800677aec033bcd0033bc02c3b86c02ccb86c141fc92d8ec02c3b8ec16530005bc0b1ae000b780b0002de05c46000b78032fa7380016f02e9ce000b78006779a019de2b0002de05d26000b780b0002de05c96000b7805817240347,
n 142 9 [588,3,80,0,1,2,9,8] 0x1a1d16876580d0e002ebeec01c005d7b586002ebe8d86005d78343a2d0efb0005820b758032f8200175e6805d784b80175e0d0e8b439ac00257a4260012bdec26000b3402ebdb60012bd21b00095e761b5b48a0d0efb68744068700057c0687000baf5d805d79a005d7828b86d45c50349f0d8002578ec012bc9053ef1d82ca6000afb4394c0015f0065f04000af817040015f000baf3402ebc5600057c0ba4c0015f5174980015f02e4b00057c012bc96000af801272345a1ca6d0e88049ccc0002ebc560175e686872314343e98a1a1f4c90d0e4648d0e01380002be002c0015f,
n 142 7 [3,587,0,1,2,9,59] 0x83b99918cc1dc2232b55b48cd559588dac3a30a8d86d046c86523148636232badcc27375942284bf9b5e612e534ec4716868b119da18ec26f613d84cec23b6d8c76943b6ceda7b0d9d94761b7b152388c00160fb1a838470823a838016d02cbf6db1b4c60ce001bf10e0cec6280ce7e3b001bf46ec63b0311d50d51181a180c1c89b208184f22b03680c579340d2629ca5ae9303140b0160f8160676030017f0160f8160663,
n 142 8 [3,80,0,1,2,9,59,92] 0xd3448c49c005ebc2cb13884d961443438cc2ccc223685b76e2db0bdb6c45638ed233471cac46d61d18546c305b28da25b1b2a236d32918ad31b1195d6e6139baca11425fcdaf309729a0d0e2dc5e9a2c46017af01614584c02f5e0135f9a16db8b3402aff156c3716281602d858429f02c00096fb18211c4c11c16309804d7ebb0b358d760157f86c0b630d802f5e8b02d8d1750017f0096f8175440ba9c75446012df0b06a26a82012df009afcd0b15d4d00abfc502ea2816012df02ea8b0025ff,
n 142 7 [323,3,80,0,2,9,8,59] 0x358466c0f12c736e691b576684f5c8c9d34a2c908992d010df748c0b7bd8c00b3c2261136ddb4c67693b23a80007d621ae1544cdbb53dd2d274e0323174cab32a93998a6dda29da4a36286d265,
n 142 8 [3,80,0,1,2,9,8,59,324] 0x1e708cc1198312c72b3456691b576684f5c1ff78b45c6c5232acc5398ad1b71d9180bd7a5164845b92ddb24a3690b31827748d83c58c00b3c2261136ddb4c63651b491bb185aa09c8ea0001f5886b855132b6a7bc99515d2d274e03,
n 142 8 [102,3,80,0,1,2,9,8,59] 0x1ac23306258e56691b576684f5c6c5232acc5398ad1b70855e463b8ad8ec2263b6a038d8ecbd00ccfc58c00b3c2261136ddb4c63651b06e760dcec8ea0001f5886b855132b6a7bc99515c1b9d8373b01b4e224e0b09985a56d2b28d946c96346ec68dea0b5b,
n 142 9 [3,80,0,1,2,9,8,59] 0x1271a1c02ccc2ccc0580018be0b65b43a2165616560029bda16d002da00537817760029bdac30014df46c30029bc33a78db4c0039f95a60039f80b000e7f6601cfecc0039f95d6001cfdcdd6001cfca12e001cffcc25c0073f07efe762302f5e969842ef488c0bd79db4c016882c1637c58002c10584c0016680537b6c00a6f00073f1401cfc360039f8d0e00263b43a205b1898e05802cf1a1c1613058200cbe13000a6f5d805379a0053780039f86c02d8c360168dc76016c63b016131ea23098f50017f131c0b1ae2638032f82131ea0898e0014de6805378ac263d52626380b098f525898e0175240127,
n 142 8 [334,10,3,0,1,2,9,59] 0x499ccfec664ce17d95803b7ecd0072b7db58746151b0da08dbeca01c57d8d80395d6e6139baca11425fcdaf309729a7638e9fb2471cedf6909bd84f61348496d8c76943b6d2d24367651d86d22800119f010c7cd835135419b09805ebe6858aea680593e281752aa4b0ae905725d49003438238cd8c100bd7c56166b18ac02c9f0da27158c6cc64a373b237258c76010c7a6c0cebe0000218f8839626cb0621300bd7d76166c5760164f86c0b88da248010bc0b89da2a9f79b1f75629b343800218f,
n 142 9 [10,3,80,0,1,2,9,8,59] 0x9386871992733016cbe38b8d96144ac2cac16685b402db76882eedb1358746151b0da08dd171b2ad8b45ca36017de02e2b3a2f66588aeb7309cdd6508a12fe6d7984b94d3b5b3b49072401afcede1c05c516b7169892137b09ec269092db18ed2876da5a486ceca3b0da4502c04c73f744160b6fc2d105a57049c261608584c00a6f5d859a16bb001cfc3605ad86c0b5b1d81679c7605d42d50416f263d47dc98e0b1af5442c1a89aa0931c00a6f342c575340073f140ba95525931c0ba921270068744049c1a1c938cc00b15859a00a6f001cfc3745c50039f817af2424e0c53c9093804c70127,
n 142 9 [97,3,80,0,1,2,9,8] 0xb7782c99da1ca60b00700181f7600e00303dac300181f46c300303c0580088fb37d80088f2bac00447b9bac004479425c00447f984b8002ca60b358002c1127098002cd00c0f6d80181e00111e28044786c0088f687298000fe05b1b43bec049c2624e08032f84c00303d760181e680181e00111e1b0088f140088f00b46e3b00b631d82ca60003f82ca60003f8032f820001fea08000fe00181e6806078ac00c0f00088f140223d260001fea4b0001fc02ea48024e0b24f100223c068712719802dde00181e2b00c0f3400c0f00088f0d804478a00447827d792049c8c9049c1649fa00003f812723540007f,
n 142 9 [10,80,0,133,1,2,9,8] 0x47e0b6582d10580380094fbb00700129ed6180094fa36180129e02c003afd9bec003af95d6001d7dcdd6001d7ca12e001d7fcc25c00ba82d102c6b817500d7f040ba82c102c938004a79a0129e2b00253c001d7c50075f49800ebe02c787059ac3c3a584c7870584c78700094f340253db6004a78003af8a00ebe1b001d7c447002e0c0b0ae0b440b830012bc1613058201afe1300094f5d804a79a004a78003af86c01d7c5001d7c7870094bc001e1c2e0de1ce9c78700594c16880b00012bc163300d7f0400253c560129e680129e000ebe1b0075f140075f05aa000b12707870377873a71e1c0447,
n 142 9 [10,80,0,1,2,9,8,130] 0x223800a27aa000a278162600011f817c6d0e1ae05b400d1f02cac00d1f02da0068f8177600347dac3001a3f46c300347c161727ca002c005b795b1c005b7d9b63800b6f2bac005b7b9bac005b79425c005b7f984b800a27ada4000513d500586b82cd6000b04161300059a01a3edb00347c002dbc500b6f0d8016de3438000a27893800289e03cb8d0e0b0982c10065f0980068faec0347cd00347c002dbc36016de28016de01615c76017363b0144f54000513c49c016530586bb4394c0687058cc0197c1000d1f158068f9a0068f8005b786c02dbc5002dbc0cd3c9f2e463b05bfe464819a78ec0447
]
def nb61 : Array Node := #[
n 142 8 [10,3,0,1,2,9,8,790] 0x85e260cefe0b040ba7c4c0563c2cbe38b8d961476c2f6c16685b402db76882eedb1358746151b0da08dad8d96c55b28d804d795b1ece2b36c72c4575b984e6eb2845097f36bcc25c00000b445b3b88ec26f613d84cec23b6d8c76943b6ceda7b0d9d94761b7b140ba85d40b830b4194e6e29b29c1c5060d44d5060c27515c1b5062ba9b069300f6f817062817063b02ea3be8050f96da698e5b751635331a3d53746611c208e33e85d3473958739bd2b745d31b698a0000076feaa47062357a83,
n 142 9 [190,10,3,0,1,2,9,8] 0x197f85f1b2c2c2885b401c00657dd803800caf6b0c00657d1b0c035fc105bec253d9bec25395d6129dcdd6129ca12e0048ffcc25c4a7059ac3c3c59ac3c39d84c3c3bd84c787000caf34032bdb63c380091f8a0247e1b1e1c2e0ca60001bc2b94c00037c1820001bea08000de00195e6806578ac0006f00123f14048fd260001bea1750000df0617060003782d105b46e882ca600025796c6601afe08006578ac032bcd058ac129c360247e28000094e0000de830048fc0006f05a20b619e3d1059ac004af2d84cb60806bf84c0032bdb60195e680fdfb6c129c360247e28094e00000de83001e1c000006f,
n 142 9 [190,10,3,80,0,1,2,9,8] 0x597c7171b2c28b401eee2bb0076c4d61d18546c368257dd9c566fb2c4575b984e6eb2845097f36bcc25ca69d9ae2e28b359dc476137b09ec267611db6c63b4a1db676d3d86ceca3b0dbd8a1688010bc2d1002178012bc0085e1608584c00caf5d859a16bb0048fc36058b67870035f9e1ea530003782c6bd510b06a26a820006f0032bcd0b15d4d0048fc502ea28160006f02ea3b007e8f23440085e1689194c0012bc2c6646080195e2b0b348cac462e98db4c5230d8f0e3b0006bf00000de058001bc0b0021785a200584c2c1002db61668160091f86d6c55b0d801afc0078700585b6996d11da6b623,
n 142 9 [855,10,3,0,1,2,9,8] 0x5bbc16cb0164f441600e004f3eec01c009e7b586004f3e8d8600cbe1301614decdf6002c01470a6e50970035dfe612e000b44166b00161477b0584c00166809e7b6c05829b8a035de1b5b48a0b2980015f0013e5300057c0005370013cf3404f3c56000af800d778a035de930002bf9258002be0179240593d1024e11d10164f298002c9e1270ee00cbe130013cf15809e79a0379e2b05370d80d778a29b816c792049c8c902d8f1d8000afb200d778002be02c9e882df60b440593df629b80009e7a8c04f3cd01bcf51829b86c06bbc514dc0b63c92d8ec058838ec00053700197c000015f,
n 142 9 [334,10,3,0,1,2,9,8] 0x2dde0b2676877d82c01c1f3dd803801e0f6b0c1f3d1b0c3e701600367ecdf600367caeb001b3ee6eb001b3e5097001b3fe612e000b7d82c71c0016082c2602c00341f01e0f6d80b000d9f140367c360b5fd2281750001fc0b9b0000ff36080007fa820003f800f079a03c1e2b0001fc00367c500d9f4980007fa92c0003f857258000fe00b7d82c16dfb1b43bec0687058cc0197c103e71580f079a1f38006cf86c0367c50011f0d816bf92010bc8c761093c8c902d7f1d80003fa6c00d9f0001fc03e71a1c1613058200b7781f3aec0783cd0f9c00367c3601b3e28008f86c02d6c7601641c760000fe9b0007f540007f1a1c000007f,
n 142 9 [10,3,80,0,1,2,9,181,8] 0xb006bf807abc05b2f8e2e36589a20f0ed007bb8aec01db1342da0b6d85ed80b61d189a8d86d0995f767159bec16ca5b1b2d8d96ca02c265b732898a12fe6d7984b94d7b35c5c5166b005800003d5ed0c76dbdb4f61b00a5e50052f0dbd8a16885bec2d10b7d8012bc007abc001afe130b5070b09805abebb0b342d76020ff86c0b16cf0e02d9eea530038f82c6bd510035fc2ea05801c7c2d41ea26aa83801c7c02d5f342c57534041ff140ba8a05801c7c0ba9ec049c8d109385a2465300257800f578006bf8051c26016af8ac2cd232b118ba636d3148c37a622e46f623117d33d800071f0127,
n 142 8 [10,3,587,0,1,2,9,8] 0x499f8dadc64ce135b401eedad7600ed6b358746151b0da095f766d6b37d95ac575b984e6eb2845097f36bcc25ca69d9ae2fed166b3bfb1d84dec27b099d8476db18ed2876d9db4f61b3b28ec36f6280b7d859ac016001bf0b507002da0597edb02c5b000df88706716c0002cd60256f0b3581fd80c1c89b208184f22b03680c579340d2629ca5ae9303140b012b7816063b02c04ade0580006fcd616b610a7c8dac46330ee1077199184466d595aacd232b118a863643148c3603ce78ecb64686764344723076bf000256f0311aa8603,
n 142 9 [10,3,80,0,1,2,9,8,92] 0xf0e10b082c2603d5e10023f00137f05f184d6d0b682db617b602c71eedad7638ed6b358746151b0c16ca5b1b2d8d96ca02dad66b76656b15d6e6139baca11425fcdaf309729a0687359e1c00b0a2c2678700897cd0b6dc59a016878ab61b8b140b016c2c33cf859ac2c71c2cd60b3f7042c261608584c0225f5d859a16bb00b43c36058b6787016d160580023c0ba85aa6b00047859aea38e160d44d5040011e0112f9a162ba9a016878a05d4502c0011e05d516016f4c8c9388c01aff4c49c059ac2d6c1637919ac1a1c2c664608044be2b0b348cac462e98db4c5230d8f0e8b2d91e9a2c0000478160008f,
n 142 10 [10,3,80,0,1,2,9,8] 0x11f85f1b2c2c2885b401c0061fdd803800c3f6b0c0061fd1b0c00c3f05bec005f7d9bec005f795d6002fbdcdd6002fbca12e002fbfcc25c00bef059afc3c5a20ed3e2cd60b440007c27e1dec10765ef613058200187e68061fb6c00c3f000bef1402fbc36005f785a57442c328fbec2df3a21695df60003e085865bf0985d37040007c2600187ebb00c3f3400c3f000bef0d805f78a005f7bc39219efc33d78ec2e5392f0e3b0ba94c22383b1f29888e24e08447a8222380061f9a0187e2b0030fc002fbc500bef498447a92c22383b0f25888e009382d124e0e8fca60ea7c1fffa249c8ca60003e3324e111fc124e0e93c660003e080061f8ac030fcd5f715a5b8a49f4c3745f4c524e461b7872493918ec1ec7919249f4c7600088e49c8c447,
n 142 9 [10,3,0,1039,1,2,9,8] 0x3a3e049f8d96161442da00e0042feec01c0085fb5860042fe8d860307e082df60037becdf60037bcaeb001bdee6eb001bde5097001bdfe612e0b3416883ce16c16530183f0980439e24e130183f040042fc560217e681a078ac0037bd2601bde2813e7a4c166b0010fc2d80043f484c0021f9170980087e00217e68085fb6c0043f000def14037bc360021f824e1fdc0ca61fde6ca61fdc0c10fef9047f70010bf34042fc563fb8006f78a01bde930fee060291e1fde0c20cfc3fb81858187f7830b831fdc93f51024e8dd1049c0021cf1271980c1f8200217e2b010bf34127000def0d806f78a04f9e1b0010fc7f7000010fc093f490010fc1fdc06fee49c8c7f7,
n 142 9 [10,3,0,1,2,1012,8] 0x3f7299fb963807ee0055beec01c00ab795b0c00ab7b58609382df60058becdf60058be4dd614dcaeb0a6e5097002c5fe612e29b81fb9639fb9ac0001fa584c0001fa4260b040055bcd0156f6d82cd053714058bc36b69142c0ca60005be6ca60005bc0c10002df9040016f00156f34055bc56000b7800b178a02c5e930002de064b0002df064b0005bc0fdca67ee58e00001fb800ab78ac055bcd049c0058bc3602c5e28a6e00007e3b0003f24194bc760002de030016f540016f,
n 142 9 [10,3,1011,0,1,2,8] 0x2da00e00693eec01c097bcb1c16fb00243f66fb00243e509700243fe612e0b34095cb1c95cd60b2c706f7340693db60b3400487c50121f0dada45025ef26700d9bc4afc604bde58e00349e680d278c384ae00243e28090f903824278a0543e7b04ae267b02a1f242c0ca600377e6ca6006ef800d279a0349e2b00377c00487c50121f49800ddf0325800ddf8325800ddf0304006efe41002572992b963812f794c1bdc560349e68dee00243e1b0121f141213c360e2e3b717240a87c760006ef92b8cc000377c0601bbe49c8c00ddf,
n 142 9 [10,3,0,1,2,9,8,731] 0x7ce008bf8127e33f7058011f80018be0b65808bfa2059587ce05b43e702da1f381776007dbdac307cf46c30f9c0580101f2d172800b00203f6745ecc0080f95d600407dcdd600407ca12e00407fcc25c0016aae0b5b48002d105adc58002c11270980b00128fc07dbdb602c00407c50101f0dada45058037f84c79b0416f131c0b03131c0b9b098e06084c7c82263800fb79a03ede2b131c00407c50101f4984c7032584c78325898e008bf80098e022fe88127634412700045fc49c660445e081f38ac07dbcd0f9c00407c360203e280baf86c0edbc9024e46481db78ec131c0698e49c8c4c7,
n 142 9 [61,3,0,1,2,9,8,59] 0x1270045fc093999273301600062f82d96022fe88595859580100f685b400b680201e05dd80100f6b0c00807d1b0c0100f48e36d3000fde569800fde02c003f7d9d17b3000fde5758007ef73758007ef284b8007eff3097001fbc00f7c4679d2d35b488cf39db4c016882d6e2c0016089384c0016680807b6c0100f0007ef1401fbc36003f780b098f3623098e06002fe131e6c005fc2638182131f20898e00201e6808078ac0100f0007ef1401fbd26131c0c96131e0c9626380013a2049d8d10093b18022fe12708e0445e08008078ac0403cd00403c001fbd2600fde2800fde0731e4812746e481cc792d31c93d4007ef,
n 142 10 [61,10,3,0,1,2,9,8] 0x47e049f8d96161442da00e00243eec01c00487b58600243e8d860048782df6001d3ecdf6001d3caeb000e9ee6eb000e9e5097000e9fe612e003a782cd679e2d15b8b3582d10001f09adbd8224e13058200121e680487b6c0090f00074f1401d3c36003a7858194c223cd94c2238182111f20888e00121e6804878ac0090f00074f1401d3d26111c0c96111e0c9622392723440938391f44024e4624e08938cc0007c100090f15804879a004878003a786c01d3c5001d3c010fc9024e4648021f8ec111c939181274ae881270b8de88049c32b7893821270cabe0003e08004878ac0243cd00243c001d3d2600e9e2800e9e0087e481271081e48021f92d11c93d400447,
n 142 9 [3,0,91,1,2,9,168,8] 0x4de8812746e88013794c009bd9638b8147334400009bc01c0077fdd803800eff2b0e7001dfed0e700b60077f851e8c16cafb001e5f66fb016c6c00f2f16ca007978b65003cbc5b73001e5e5097001e5fe612e0004c3c2394c00987877298004de000036780261e2d877004c3c5b9ce001dfe2b00eff3400eff000f2f59807978a0079785b001b3c16d288000261e003678b69001b3c5b16e0036780077f9a01dfedb003bfc003cbc500f2f0d8009878323780013794c0a3cd94c8381a2024ee89388c02d851f2e2e330b6001dfe68077f8ac00eff000f2f1403cbd2600261e1606000261e0ee003678016c9
]
def nb62 : Array Node := #[
n 142 8 [99,10,3,0,91,1,2,9,8] 0xc4b1dabb3427ae5598a7315a36f1538a99984cc2d2b69596ccb6698b592116e4b76c928da4760715301b20656036c9964c068301a52d246a711184cc4656d118d948da69238ce8dc46071538a9f1878c2d2b695964cb2641cb61694b4a5aaea3723,
n 142 9 [10,3,0,91,1,2,9,8,59] 0x24e0009bc6649cccb60b2f8e2e3658512b68e56d20e6b47695803d7b5a3b6ee2bb68f76d89ac3a30a8d86d046d6c6cb62ad946c0233cab65b38acd6eccb115d6e6139baca11425fcdaf309729a160b1de03839fba21e716c3ce0020deb6330b04026ef158b6162b00a2fd66b62adacc0003b79c1c5b3838b698921322e111709a41009bbcd16d2680517e2ad86c0076f06e1f480207818393f03a907540607c0c8380c7de6e29b1f703880c1c89b208184f22b03680c579340d2629ca5ae9303280c2c0c000ede09c064b834a0c9606480009bd1012700026f24e3346e0804dde2b68e6a371580517e1b5b151b86ce0e00003b7a375424e0c53d546e03,
n 142 9 [361,10,3,0,1,2,9,8] 0x3a3e0b65811afa20b00700227f7600e0044fdac300227f46c30183f040584a7b37d80148f2bac253b9bac2539425c00a47f984b800b0010fc166b00087e90980043f22e130010fc0044fcd0113f6d80087e00291e280a4786c0043f0594c3fbcd94c3fb81821fdf208fee00227e68089f8ac7f700148f140523d261fdc0c963fb8021f92c7f700594c168811af94c0021cf058cc060fc100113f158089f9a02c129c360291e28000094e3fb8002c06046be882ca60b4408d7ca60307e1300873c16130183f040044fc560227e681a078ac129d260291e2894e00087e4b01fdc4a701fdc000043f,
n 142 9 [10,3,0,91,1,2,9,178,8] 0x747c28e107001d1f0a385107f76803ddc57600e041da20e5620e5620ed0b60883d1b412beece2b37d9622ad94b6935b930b6eb7309cdd6508a12fe6d7984b94d0b443ce01eff0b298b600283f0003f0004af5b198582019978ac5b0b15805b5eb35b156d669358014fc5b4a22da5ada58b695b2541c8b8445d41d2080665e68b693402daf156c3600f7f83b4fa40203f2530013f10009f29e5116c000283fc8ac02dfb4016fc5796b29314e50a749e4ac82c05b04ec92c05b27a8a375323747a530413f800a0fc000fc0012bd6c67d0ba68e72b0e737a2b00b6bc36b62f4360053f00007bffaa91e446af59,
n 142 8 [586,10,3,0,91,1,2,9,8] 0x312c76aecd09eb956629cc568dbc54e2a6661330b4ada565b32d9a62d64845b92ddb24a3691dd621ae1544cada9ef265934daa9b49d3f54e2e84cdd2b6ba365e90d3d3ae0331f5ea9c54e213309995b4ada19ca19ca165b5574a7480e6ea23,
n 142 9 [10,3,0,91,1,2,9,8,130] 0x747c00303e5b1e9d4dc651f8c253685e0f69590715817bf2b690768f4ea6bb02f7f76d53358746151b0da0942eff964d6d260543e4cab62b63d9a9acdb1caa62badcc27375942284bf9b5e612e00c0fa53800607c79c7a729fa71f70b2980149f94719858200bdf8ac0bdf9a162b00543d660543c534eb3496d2c8392cb6920e49ac00b5fe9cd6953242645c222e1348200bdf9a05efdb69340150f140a8786c01e4f018cf001e9c1fde6c10013e260013e0cd84c017bf340bdf8ae6cd00543c502a1e939b2a6c1615c1382b82e6c13a6c9615d20ae4b9b27a0e53fa00181f24ee8fba37532371f7e94c0009bca38cfa174d1ce561ce6f45600a8786c0a878bd0d8016bc0001e4f1fde6c460b7fc8fa9b,
n 142 9 [10,3,91,1,2,9,8,92] 0xaae02d84b648b62dcb6483d39ade9d6f8c0b61393da016c007d7b471c007d7dd8e3800faf6b0c007d7d1b0c05b280177e2d8d800bbf2ad94005dfd9add9800bbf2bac005dfb9bac005df9425c005dff984b8002cde2d9d8003d3adc5bd39ac7a7002cdf16080166f0b04003ebc5601f5e6801f5e00177eb300bbf1400bbf2d92c00b6483d38e3bd39ada9c71c0b6132d8216c003ebcd00faf15801f5e00177e2805dfa4c0059bc2c0c00059bd16000b3780d4e0f4e6b7a75b46e3d380004de5b1980d4f82001f5e2b00faf3400faf000bbf0d805df8a005df8aae00705ea82d91aa0705e03,
n 142 9 [590,10,3,0,1,2,9,8] 0x3d394de9c99c07a70021df7600e0043bdac30021df46c303ce57d80178fb37d80178f2bac253b9bac2539425c00bc7f984b894eb695b480025f8b5b8b0004be90980025f22e1300097c0043bcd010ef6d8004be002f1e280bc786c0025f07a77dbd394da9df603ce131e704b6130010ef34043bc56aee682538a02f1e932d8a0004be48012f92c1e707a729bd39e7631e9c00026f5b08e3301a9f040043bc56021de68023f8ac129c3602f1e28000094e0461ea81e7235408c3c0602538004de01f7f8f38cc06a7c10010ef15808779a008fe2b04a75980bc78a25380012fa2c0097c900097c08c3d06079c2d060461e031e9c000025f,
n 142 9 [10,3,0,91,1,2,9,8,165] 0x1d1f3d38a3b68c83d18a3d1b4839a52f7796bb2976b2c2db8c51e8dae32ad94b6735b732d8a4cf6796b326705b2b9b8cb6e65e31425fcdaf309729a0026f008378b616b6163d39338b6164ce0020deb6e32d8580741e2b16c2c560148facd6c55b598b645d6c8b8b695b48b6005cf16d3964b8c0173c45dc6005cf00e83cd16d2680523e2ad86c023af0657f000d4f907640607c0dfdc7a7cb4d9479b000d4fb8c51f206e3c8ac0da0315e4d03498a7296ba4c0ca03058008ebc1380c970694192c0c90004de46e49d1b96dd65a374ce46ecbe9338009bc028fc6e9a39cac39cde8ac0291f0dad8bd0d80173c00023afeaa46062357a03,
n 142 10 [10,3,0,91,1,2,9,8] 0x3d3b2d6f8d107b7fc6cb7a745e9c01c003d7dd8038007af6b0c003d7d1b0c007af94e57d8008cfb37d8008cf2bac00467b9bac004679425c00467f984b804a70cb3e53094e95ca600001f894e24e08003d78ac01ebcd001ebc00233d660119e280119eb6935855707b3e6b0aae909855722e13155c001ebcd007af6d800f5e00119e28046786c129c017fc1e9ca7fde6d107adf36537a745c5c1fef90983d0fc825b098003d79a00f5e2b001ebc00233c5008cf4982538658f03004a744705572555c963ce4bd3a249d1b94c1e77a374493f4a600001f9270745e3371704001ebc5600f5e6800f5e00119e1b008cf14008cf155c0004a77f754939180c1ec791aafee03,
n 142 9 [10,3,1010,0,1,2,9,8] 0x1047b2c093f1b2c0823d10580380124fbb00700249ed6180124fa361806bf8202c007bfd9bec007bf95d6003dfdcdd6003dfca12e003dffcc25c00587878b3587874b0987877b098f0e00249e680927b6c787000f7f1403dfc363c381047a20b7d82d10208f7d809384c49c100d7f09800927aec0493cd01fbf5d8007bf86c03dfc5006bf0d80000def0e4b0000df5298000de058d70001bc035fc10000df5040006f00124f340493c56000378007bf8a01efe930000df5258000def0e4b0001bc0093f51024e8dd10208f29800095e24e3300d7f0400493c560249e6824e001efe1b00f7f1401afc360f0e3b787258f0e000378f0e0000037812723540006f,
n 142 7 [1009,10,3,0,1,9,8,333] 0x2984660c4b1c6c50dacc50a939da2c768b1d84b9c6c76503540711ae035406545706e760dcefa6374c6e84cdd1b298dd3be88fa5668ad76d3d709a3651b06e760dcd15b48fa47d,
n 142 8 [10,3,0,1,2,9,8,333,1008] 0x328794c4c1098cc18963865af35a3959a2b5d9a13d71b1436286d6629cc568db9d81b8ed163b458ec2263b6a038d8eca030b01edfac435c2a8995b53de4ca8ae0dcec1b9df446e98dd31ba13374adae8d94c6e9df447d,
n 142 9 [10,3,0,1,2,9,8,333] 0x24e13f7024e667eeb610003f00020f440083d9600107923b472b00271ed68ed0023cf68ed00271f76d1eec009c7b586004e3e8d860467e0a471ba2e36003e7cb45ca003e7cb45ca003e7ece8bd9800f9f2bac007cfb9bac007cf9425c007cff984bad94d5b3b00fbf0e0f160cbbe1c1ced6cec383c5adc587073b0987077b098e0e00271e6809c7b6c707000f9f1403e7c36383801ef9f381edfaa23865cfa9f3923a23800107a20041e3ee48e8809384c49c12d84c004e3cd0138f15868e001f3e2807cfa4cb6283838edc1c0dc79c76001078e0e0000107812763440020f000563c49c660467e08009c78ac04e3cd019df158007cf86c03e7c50076f0d83838ec00076f01edf5409391aa03dbe03,
n 142 9 [66,10,3,0,1,2,9,8,130] 0x32ff0017f796c0020f5371947e3094de5da5641cade5cada41cdf2edbb535df97bb6a99ac3a30a8d86d04a17afcb26b6936e72ad8ad8f66a6b36c72a98aeb7309cdd6508a12fe6d7984b94d3b2d83720e06e5b3b20e3b35c5a9a2cd676a63b09bd84f6133b08edb631da50edb3b69ec367651d86dec5000041e0000df3608009f130009f066c260238f9be5c5736680319e2818cf49cd953606e15cec15c0de6c76f2fd0017f7927747dd1ba991b8fbf4a6002b1e51c67d0ba68e72b0e737a2b00633c360633c5e86c00b5e003c9e00037cd88fcb91879704e002fef12700083ca60083c7dc2ca600a4fcfdc66160808e3e2bf2e6858ac018cf0d818cf14d386c03c9e00006f9b05f970b04e9b0005af,
n 142 10 [66,10,3,0,1,2,9,8] 0x20f658127e36580107a2d1da00e0025beec01c004b7b5860025be8d86004b7d172bec002ffd9bec002ff95d60017fdcdd60017fca12e0017ffcc25c005ff5b3b3585578b3585573b0985577b098aae0012de6804b7b6c0096f0005ff14017fc36002ff8010794c0037cda210b3e6ca6001bc0d1012709893825b098004b79a012de2b0025bc0017fc5005ff49800bfe0aae3b5570371e71d80107a2049d1ba20041e5300000fc49c66e2e08004b78ac025bcd0025bc0017fc3600bfe2800bfe2ab8094e000dea81272354001bc060041e881270cbfe88010794c00003f12719b8b820012de2b0096f340096f0005ff0d802ff8a002ff894e0000dea81270cbdea8003780c0557
]
def nb63 : Array Node := #[
n 142 10 [1007,10,3,0,1,2,9,8] 0xe0fb2c95d12576580e0fa216d00700147f7600e0028fdac300147f46c30028fc16fb000ddf66fb000dde5758006ef73758006ef284b8006eff3097001bbc095d1257358012b824ae13058200147e68051fb6c00a3f0006ef1401bbc360037780e0f94c2e6d1257298012b84c95c10b030980051f9a0147e2b0028fc001bbc5006ef49800dde048de4b2d92e2e4b04e064812b94c95d101c1f29807ee1279ce00147e2b00a3f3400a3f0006ef0d803778a00377838b8edc5c90246f1d80000f80c0007d502b4f0180e0fb2c95d12576580e0fa21fb800051f9a0147ea30028fc001bbc5006ef39800dde048de22e12bb8b88b81237920569ea84ae0003ea815a780c03f7,
n 142 9 [10,3,0,1,2,9,168,8,130] 0x62f80079bc49c0045f29858fb81600c5f001e6f12b8008be530a381fb805b416560b2b05b416dbb2982eedaa62b0b2b059a16d00b6d18cc1746d19809c00b5b15b1ecd4d66d8e069c6c028e013de058051ccc5097f36bcc25c009c0079bc004ea68b35a4a60159f90724089bcec016bc257198a38b749992db18ed2876da5a486ceca3b0da4500008be0002de058009f0b0013e05cd85a6c66002de0013e33000b780cc3e6858ae6cd01983c502e6ca9b25857482b92c009c003cde49c1dc7dc23a98238fb80001fb87734cb958cb9a1dc5665c50ee360ee29970d877240567e51c90ee3b000b780169b,
n 142 9 [10,3,0,1,2,168,181,8] 0x1b4f358e2e004efccd101b4f44093f1a20369e53001b3c0026f0001b3c95c01c007b7dd803801ede0f3805b001ede56c3001eded6182d95f6002c3ecdf602d9400b0f16c6c00b0f16c6c00b0f16ca002c3ca12e002c3fcc25c02d8006cf8b35800d9e0277e0bb9e000009df800d9e001ede6807b7b6c00f6f000b0f1402c3c360058780da794c0a3cd94c95d1013bf1980009df800b7809384c49d41c2d8007b79a01ede2b003dbc002c3c500b0f4980161e003678016c2dc06d3d1024e11d101b4f29809df8cc0004efcfdc0026f0000f6f15807b79a007b780058786c02c3c5002c3c001b3cf600d9e16e0036781dffaa0938a3aa077fe03,
n 142 9 [10,3,0,1,2,168,8,165] 0x317c000003f7024fc658e012b80165e147a300165ed29700165f7652e00597824e00597851da0059784ae00a3800b1f2933800b1fb3267002c7c1270051c0058f9425c0058ff984b80163e04ae33257013bf058cc00117cb1c0117d6e2c1658e024e00b9e24ee35b3b005cf000b2f3402cbdb60059780058f8a0163e1b002c7c095c005bc95c661606002de0008be58e008be51e6c2c0cb1c049dc624e032fe5b718005979a0165e2b002cbc002c7c500b1f4980163e0555e4b2d9217064b04e064800001fb9338022f963807ee000165e2b00b2f3400b2f000b1f0d8058f8a0058f81557920938a3920555e3b03c1f5412705aa0783e03,
n 142 9 [10,3,0,1,2,9,8,585] 0x49c0000fdd10178fc0045f0a3958025fe14768012ff694b8012ffbb297004bfc127004bfc28f4612b869c6c01470022de52670022df664ce008b7824e00a380116f284b80116ff309700eaf356cedddcf3a555c89dddcf39daab80022fa2008beb716004ae332577182c660033178097fb6c1668008b78a022de1b5b48a16067ce09f288e44e7ce09c0d11c00117d10045f1f7002577192b8cc2c0dc60025fe68097f8ac2f268008b78a022de932d8a0553e4b2d9217064b04e0648001fb93380837e00001fb80097f8ac04bfcd00eaf158008b786c045bc50125f0d8154f92049d1b920553e3b03c5f5412705aa078be03,
n 142 10 [10,3,0,1,2,9,168,8] 0x117d1024e0aa3d10045f298022fb2c09383caf658022fa2007ee00e00267eec01c0099f049c004cfb404cfb4012700133f460267e8c0099f2577d80066fb37d800cde09380066f28066f28024e0019bdcc0337b980066f284b80066ff30970019bc0117cd679e2d15b8b3592ba2024eaae24eeee0024e335b7b0793e2dd6d23300099f340267db6004cf8003378a00cde1b0019bc0117ca651e6d1078ff365325744049d11c49d4dc0049c00b7e449c660938004cf9a0133e2b00267c0019bc50066f49800cde00d9e4b2d925b258f392008be8812708e88022f94c0003f7093ce700099f15804cf9a004cf80033786c019bc50019bc01b3c9024e0e8bc9006cf1d800b7aa049c1d27aa002de03,
n 142 9 [10,499,0,1,2,9,8] 0x1fb86b9fbb2c06efc35c2da00e0015beec01c002b7b5860015be8d8600cbe082df6003c7ecdf6003c7caeb0a6ee6eb0a6e5097001e3fe612e29b80ddf9acf3c586b9fb9ac0001fa4260000fdec260b040015bd3dc015bdb60b4f7053745700f1f0dada515c0fddf67ee1ae0377efb00014dc0015bd4600ade9ee0379ea305370d8078fa2b8a6e00007e3b0003f3a70201f1d81fb94cfdc35c00003f700056f15802b7a7b80de78ac14dc3601e3e8ae29b80001f8ec000fce9c0807c76000af81272354127,
n 142 9 [10,3,499,0,1,2,9,8] 0x3f744fdd960377e882c01c002b7dd80380056f6b0c002b7d1b0c0197c1016003c7ecdf6003c7caeb0a6ee6eb0a6e5097001e3fe612e000b44fdcd60000fd21300007ef61300059a00adedb0160a6e28078f86d6d2281fbbecfdd101bbf7d8000a6e000adea30056f3406f3d460a6e1b00f1f1453700003f1d8001f920403e3b01bbf298002be7ee5300057c00053700056f34015bc56000af829b8a01e3e9300057c0807c96000af8001f92c0015f0003f7299fba200001fb8002b78ac015bcd01bcf15829b86c03c7c514dc0000fc760007e48100f8ec0015f00197c000015f024e4649c8c0015f,
n 142 10 [588,10,3,0,1,2,9,8] 0x7ee89fbb2c096fd12570070012bf7600e00257dac30012bf46c300257c95df600187ecdf600187caeb000c3ee6eb000c3e5097000c3fe612e0030f812df9acf3c5a27ee6b00007e90980003f7b09ada4100095f340257db6004af80030f8a00c3e1b00187c096fca651e6d13f72992ba2024e1312704b61300095f340257c56004af80030f8a00c3e9300187c08afc965b24000fc963ce481fb94cfdd10000fdc00257c56012be68012be000c3e1b0061f140061f00003f1d8001f920457e3b0015f540938447f540057c0604b7e89fb94cfdd100939980004af8ac0257cd00257c00187c3600c3e2800c3e0457e487ee0007e48115f8ec0057c93c4707ee1993c938663f0093f40061f,
n 142 10 [1022,10,3,0,1,2,9,8] 0x7ee89fbb2c0c7bd10b6803800a4fbb00700293c12700293cdef460052782df600183ecdf600307824e003079f1dcc003079425c00307f984b800c1e04ae89fb9ac0003f049c0003f38b8b7058cc00293cd00a4f6d80149e000c1e28030786c0060f031ef2985cda27ee530095c0003f925719824e00149e6805278ac00a4f00060f140183d26003078116792cb648001f92c13819207ee533f7440003f7000a4f15805279a0052780030786c0183c500183c0000fc760007e4811678ec00007c060003ea806ef80c0c7bc99cfdd13f7267009384000293cd00a4f18700293c00183c50060f20700183c08b3cf61fb8001f9ec08b3c900ddf643f70001f64024e1dc0060f,
n 142 8 [252,10,3,0,1,2,8,59] 0x252f2b0b2b059a16d00b6dda20bbb69638dad8d96c55b28da9b80b8acd6eccb11425fcdaf309702da5ada58b60dc00dfc05a22da5c496db18ed0c76da5b4961b06e50370da58a05d42ea05c185a0c7dc2bc415c7de0e2c8ae0da8315e4d83498a72853a4e0cac92e0ded064bc9ec0091fe58e05b01dd3c56166b18ac0602f0dad8ac6366325a3706e46e4b630370332f80168302ccc2c660aa5e0247f8fbf1c5c63ee18822bc36b0c56168293eb2bad2612824b137b0992c27b13418720a0c4d9091b99b18cc8dc263,
n 142 9 [10,3,0,133,1,2,9,8,59] 0x4a5e00c63c66166602d97c7171b2c2895859582cd0b6805b6ed105ddb626b0e8c2a361b411b5b1b2d8ab651b0062f017159add99622badcc27375942284bf9b5e612e00b44e20e05a471070012fd10b1f70592b820b0923e16082c9380633e6858ac2cd00bffc502d6c516d2d6d2c5b06eaae059c1c5b4b892c267070b09a582018cf9a16db4b692c360dca06e1b4b1498e00b0ae1615c0b830b418fb857882b8fbc1c5060931c2c1831305715c1b5062b0ae6805ffe28170628070704c7000097e02d8cc238411c66c6080633e2b0b358c56017ff86d6c5630d96d8d1b9272370076f6324e6325a3706e46e4b63037263801683,
n 142 9 [10,3,0,1,2,9,178,8,59] 0x939a1c018be05809c00c1f442c7dc2d10d0e330b3308011f80183e885b2c28826395859582cd0b6805b6ed105ddb5105b416560b2b05b416da3041746d046c34a78d956c50441e51b0080f0171598220fb30027002d6c575b984e6eb2845097f36bcc25ca69dad9da4839203dfe7600a7e0060fc516b7169440453e00b001384f6a0e9092db18ed2876da5a486ceca3b0da4502ea17502f216c8fb8009f88004f8fbe510b0693f0000c3ff22b00b7ed005bf15e5aca4c539429d2792b24b26381792400060f8093808a7c0061feb6631984708238cd8c1019c7c56166b18ac0220f0d8220f158c6cc64a373b237258c764c7002d9,
n 142 7 [348,10,3,0,1,9,59,92] 0x29c64385f9c11984a1b28d8a1b0a9392d716e8e2611308d946ca068301aa03540659301a0c0e2c6002fe233309984a3651b01c3f467a81d40dadb159a567ae1346ca6b6cd15b4acd2b,
n 142 8 [10,3,0,1,2,9,59,308,92] 0x44b679ca7190e38e109844c1098cc2d6db423ef9b69cacd1584f5ca1b28d8a1b14367315a36e4ada2cf3b5c5ba389844c3b6ddb68d946cb5886b80dac04b7c2a8995b53de4cb26a82bd62c6002fe023be233309985a56d2b28d946c070fd19eb37563,
n 142 7 [348,102,10,3,0,1,9,8] 0x312c72acc50a939dc5ac7612e71b1d940e235c06a80ca8ae0dcec1b9d9198c46133118d94c6233b1ce460001e538b59984cc251b28d93503a81b4d8c8dabb69eb84d1b28d8373b06e68adae918acd2b
]
def nb64 : Array Node := #[
n 142 8 [102,10,3,0,1,2,9,8,308] 0x1c713042712c708fde6d776aecd09eb8d8a1b598a7315a36e7606e3b8b58ec2263b6a038d8eca06ac435c2a8995b53de4ca8ae0dcec1b9df446631184cc4656d118d94c6233ba918000782f4794e2d6661330b4ada5651b28d9350af50aed36323,
n 142 8 [348,10,3,0,1,9,8,59] 0x7f0f0201f811380b65f1c5c6cb0a244e3644e522729138d80b8acd13d99622badcc273759413b08fde76022790e76034afc51611f7e2d3125f9dec27b7e748490d9d94761b48a000467c0c2c063ef3714d8fb81c4060d44d5040c4c06935ae52d7498194064b834a0c960648100fc00227631984708238cd8c101523c3689c5631b31928dcec8dc9631d81b57c00b01959f3b42da00077bc17760077bcd068c4d460b44cd144b8d84b8ad1b349db3b6d92d3b3552b0315aad019598da16d001def,
n 142 9 [10,3,0,1,2,9,8,59,308] 0x98e0160b6fc00acfc02c4c00233e7ee6870227016cbe38b8d961440467c34b782da0b68077bcac2cac16685b402db76882eedb1358746151b0c1138d8016b63644e3644e522729138d80b8acd13d99622badcc27375942284bf9b5e612e534ed6cec00233e79c76121fcec044f21cec00ebf8a2c241fc5a62484dec27b09a424b6c63b4a1db696921b3b28ec369142c01bfc00467c131ea3ef3714d8fbd519b06a26a8336130077bcd0b15d4d01203c502ea5549615d20ae4ba9216023be001d7e00113b18cc238411c66c60803bde2b0b358c560240786d138ac63663251b9d91b92c63b26380169b,
n 142 9 [99,10,3,0,1,2,9,8] 0x191e880647b2c000c8f0051fc0bbb0028fed6183e7a36187ce02c0037fd9b638006ff2bac0037fb9bac0037f9425c0037ff984b87ce00191e8806479ac0016082c2602c004a3f0147f6d80b0006ff1401bfc3648e282ca62638064794c2638182131f20898e0028fe680a3f8ac4c70006ff1401bfd26131c0c96131e0c9626380064794c006ff00323c00117f058cc088bc103e71580a3f9a1f380037f86c01bfc50175f0d80db79291c8c760e4fc8c901b6f1d898e000b0180064794c04c700317c0117f05b8c088bc103e71580a3f9a1f380037fa4c01bfc50175f4980db792016b6480db792c3e70131c0000c8f,
n 142 8 [99,10,3,0,1,2,9,59,92] 0x14c06dbc213046616b6c5668ac27ae50d946c50d9cc568db92d716e8e261130edb76da3651b281a0c0c3effb580d9032b01b64cb26034181c58c005fc46661330b4ada5651b298c8dcc60b0389f789f71c7e30f185a56d2b2c9964e2c2e2c2d5635c70b,
n 142 7 [323,99,10,3,0,2,9,8] 0xc4b1dabb3427ae98b59211325a021be0713ee03640cdb80da9694b49198c46133119b7691a446631181c4fbc4fbf1878c2d36ed36e94b4a5aaeb191babc4aa4e6629b768a7691526523174e4c593,
n 142 8 [99,10,3,0,1,2,9,8,324] 0x2984660c4b1cacd15aecd09eb8489f1523956629cc568db9d9316b2422dc96ed9251b481a0c0713ee03640cac06d932c9952d2969d31198c461331195b44636523488cc6230305caf89f789f7e30f185a56d2b2c9964d29694b55d6323,
n 142 9 [99,10,3,0,1,2,9,8,59] 0x50cf0022fe330b33016cbe38b8d96144ac2cac16685b402db76882eedb1358746151b0da09238d9239491ca48e3602d1247b32c4575b984e6eb2845097f36bcc25c0007be06dbc90917e90123c516125be2d312426f613d84d2125b631da50edb4b490d9d94761b48a4c7008cfa6380c7dc98e163ee07101839136410309e45606d018af2681a4c5394b5d260650192e0d283258192000323c91d8c0191ec63308e104719b18200a3f8ac2cd6315800dfe1b48e2b18d98c946e7646e4b18ec98e00b04c70006478fb826380317c167eee30b040147f15859a162b001bfd2691c502cf39205ad920580119f072ff318000c8f,
n 142 9 [10,3,0,1,2,9,181,8,59] 0x49c004de0106f00c5f879c0155f445b0b4400137b8d6f8c4c2c26cbe38b8d962688383958699f2b6859a092fda560173e12bc576092feeda8879c05b0b35874626a361b42636b6365b156ca360109e55b2d9c566b7660b652d8d96c6cb652d95cc265b732898a12fe6d7984b816c8bad91716ded6dec5b8b445b7b440b0000062fda18edb7b69ec36014bca00a5e1b7b140c2c0ea09d5023ff0304e031f79b8a6c7dc0d1034c780062fc1380d41f226ca838184f22b03680c579340d2629ca5ae9303147077b4185c1819ec000aaf80938041bc00317e7ee0004de24e11d8c260125f8ac125f9ac62b01a5fc36b62b18d98c45d1bbd91b88bb1bd98d509385aac603,
n 142 9 [10,3,0,1,2,9,59,92] 0x383804bfe03838b612da22d8996d10fdc16ccd6ccc0b61b03da016c007ff958e3800fff68e3800fff6b0c007ffd1b0c05b2800f7e2d8d8007bf1b5b1b000f7e55b28007bf2bac003dfb9bac003df9425c003dff984b800f7e02e385b0e0f166b1c1c95c261c1e2c263838007ff9a01ffedb003ffc001efc5007bf0d800f7e5b1f7002da2125bc0cd604b7ea38e120fea6b025be0638e05b0996c10b6001ffe6807ff8ac00fff0007bf1401efd26003df8e0e005b4596d12d8938e0e2d8017f0000fdcb63325704003ffc5601ffe6801ffe000f7e1b007bf14007bf0707458b68dc707012df5416c1637aa025be03,
n 142 8 [323,10,3,0,2,9,8,59] 0x69bf016f7811396d81d97c7171b2c289139b72276913b489c6dd13b6ee2bb44f76d89ac3a30a8d86d6070000ede760f85e2dc5a22da62484c8b8445c269092db50ed2876da4d030913e06022760e031f79b8a6c7dc0e203607c89b2c0e0613c8db81b40636f9340c970694192c0c90016f7a202d8cc238411c66c6c0e034d78dba27358cdb98c946e7646e4b19d98d516c1ff7aac6031b4a72ad94000e7fd9add9801cff1466e61398cca114df336ef334a6dc5246cec36494ec541c981a4d065030d98cb65001cff,
n 142 9 [10,3,0,1,2,9,8,59,324] 0xf3800b61330b1980c5f84fdc004de044e5b0597c7171b2c28891c05b0b2b2272b2276913b489c5689db7715da27bb6c4d61d18546c368200ede1a73cb652d94039fe36b6365b156ca3694e55b2d9c566b766588aeb7309cdd6508a12fe6d7984b800ede01f7e000ede0e0e2dc5a22da62484c8b8445c269040397f345b49a00e7f8ab61b48a06160602d82701848bf030113b07018fbcdc5363ee07101839136410309e45606d018af2681a4c5394b5d260650192e0d283258192b6026be003d380b63308e104719b18201cbf8ad139ac62b0073fc36b62b18d98c946f1646e4b1c598d516c2177aac603,
n 142 9 [102,10,3,0,1,2,9,8] 0x83d10020f65800041e0021feec71c0043fb5860021fe8d860b655b2800fbfb35bb3001f7e57584a7737584a7284b800fbff309700b6383801079ac3839d84c383bd84c70700087f34021fdb63838007df8a01f7e1b1c1c00083d10020f1f7247440b6132d8216c0021fcd0087f15abb9a094e2807dfa4c2d8e0e005b1d8001079ac00fbf00083c00158f2d8cc08cfc100087f158043f9a033be2b04a70d807df8a000025380ccfaa0b646a80ccf80c00083cd603838020de00ac796c660467e080043f8ac021fcd008f3c129c3601f7e28094e00333ea82d85aa0333e031c1c000020f,
n 142 9 [102,10,3,0,1,2,9,8,59] 0x24f780158f19ad9996c165f1c5c6cb0123d7734043fb4048f15d8087fbb6c4d61d18546c368236b6365b156ca3694e55b2d9c566b766588aeb7309cdd6508a12fe6d7984b94d383801dbce0e2d9c1c5b3b88ec26f613d84cec23b6d8c76943b6ceda7b0d9d94761b7b14003df0333ea8487fa8091e29b1f703880c1c89b208184f22b03680c579340d2629ca5ae9303280c0de0ced0606e063b000041e02d8cc238411c66c608010fe2b010fe6b18ac00fbf0dad8ac61b1c1c76001dbcc6a800f7c1fbfaac60300e0e049ef07070083796cfdc661608010fe2b010fe6858ac00fbf0dad8ab61b000ede98ea8580c2d50b6630b2370707,
n 142 9 [10,3,0,1,2,9,8,59,585] 0x127000003f78b8d9666891395b42da44ed2b0b2b2272b685b489da56165612bc57689eeda8824e66a344f46089c6cab6522728dad8d9138d956ca44e51b5b1b095e2b344f665441273339a27732998a12fe6d7984b94d3b5b3b49e724062fcecf38ed6cec044e79cec0045f8a2d6e2d3125c6f6667b71a4cc96d8c76943b6d2d24367651d86d22818581e413b20233e0609c061606022704e031f79b8a6c7dc0e20319e78d91981b8f22b03680c579340d2629ca5ae9303280c970694192c0c90001fb8049c6611f8c11c66c6e301737c5689cd631580837e1b44e2b18d98c946e7646e4b19d98d509385aac603,
n 142 10 [10,3,0,1,2,9,8,59] 0x49c03f70d47e660aa3ccc93849384171d15c7658b8e0167cac02cf9580059f68059f6800b3e2e380059fbb00b3f7600167dac3000b3f46c300167c02078d8040f1b00081e50081e500103c5c700081f660103ecc0020795d600103dcdd600103ca12e00103fcc25c0040f0d45e761a87cef83a555c3507a529f839daab82e3a2b8e10ffe2c95d125709f077b042297bd84c49c100059f340167db6002cf8002078a0081e1b00103c34ff81869ef0398f54470d25f53e798e0688e0b8e8ae38fb92ba24ae0cc7c84c24ffe41127098002cf9a00b3e2b00167c00103c50040f4980081ee0e4b98f06484a4f8325cc7032400171c93b18b8e01fb92708e332570400167c5600b3e6800b3e00081e1b0040f140040f7072493a371d83cef46e4b838ed31d524e0e47c060ea7c1fffaa98e03
]
def nb65 : Array Node := #[
n 142 9 [10,3,1006,0,1,2,9,8] 0x1d7e5300ebf2670003afc00d67dd803801acf6b0c1f3d1b0c3e7016003d3ecdf6003d3caeb001e9ee6eb001e9e5097001e9fe612e1f380075f94c03afcd6000b0449c2602c00341f01acf6d80b000f4f1403d3c36b691400007f00ebf298000fe024e1312704016ef03e75d80d679a1f38007a786c03d3c50011f0d81397925b1d8059071d82ca60003f8075f94c0007f0065f040003fd410001fc006b3cd01acf158000fe001e9e2807a7a4c0003fd4960003f805d490f9c0003afca601d7e3ee0075f80d0e24e330065f040f9c560359e687ce001e9e1b00f4f140047c3604e5e48127232409cbc760003f801d7e000003f812723540007f,
n 142 9 [10,3,0,1005,1,2,9,8] 0x1e9ca6f4e4ce03d380120fbb00700241ed6180120fa36182d95f6003f7ecdf6003f7caeb001fbee6eb001fbe5097001fbfe612e16c00025f7a7358004be00137807dfe24e3301a9f0400483c560241e68023f8ac003f7d6601fbe2821dfacc2d8004bef4e6b0004be90980025f22e1300097c00483cd0120f6d8004be001fbe2807ef86c0025f049c01e9df6f4e536a77d816c2624e085b00120f340483c561a38007ef8a01fbe9302d85818016d11c0025f002d920f4e537a724ec63d380004de24e3301a9f0400483c560241e68023f8ac003f7c3601fbe2821df86c0025f1e9c000025f024fd240025f04a8f5409391aa0951e03,
n 142 10 [97,10,3,0,1,2,9,8] 0xb8e535c72670171c004dfdd8038009bf6b0c004dfd1b0c009bf2577d80057fb37d80057f2bac002bfb9bac002bf9425c002bff984b800afe0b8e535c73592b94c95c26b6f6089384d6d208004df9a0137edb0026fc0015fc50057f0d800afe0b8efb5c72992bbec049c2624e096c2600137e6804df8ac009bf00057f14015fd26002bf8012f92cb6496c963ce482e392763171c03f71271992b8200137e2b009bf34009bf00057f0d802bf8a002bf8012f92049d1b92004be3b0007f5409383a3f54001fc06b8e49e2002bf807ee24e33257040026fc560137e680137e000afe1b0057f140057f0025f2409386a5f240097c76000fea81270d49ea8003f80c05c7,
n 142 9 [787,10,3,0,1,2,9,8] 0x62cf0be36581337a216d00700235f7600e0046bdac300235f46c302eaf0416fb094f66fb002d9e57584a7737584a7284b8016cff3097129c166b006d7c2d801b5f484c00daf917098036be00235e6808d7b6c01b5f0016cf1405b3c3600daf85c194c0046f857298008df83040046fd4100237c0046bcd011af158011be002d9e280b67a4c0046fd49600237e0c960046f81337a20b6c688133794c001abf2d8cc0babc10011af15808d79a0b15825386c05b3c50000129c00237d06011bea8011be04cde53041c2d82d102eaf0441c6620e080357e00235e6808d78ac1fabcd04a71405b3c36025380000046faa011be8300237c04a7,
n 142 9 [10,0,133,1,2,9,178,8] 0x2cfe15d1002cff068800047e0b65811efa222380097f680380097fbb0070012fed4180097f2b418012fe05b40097f02e8c0097f0160024fecdf60024fcab6500160024fcaeb00127ee6eb00127e509700127fe612e0049f811ef94c16882ca6047be880b3fa0c000053f000059fc71700097f34025fc56004bf80049f8a0127e930024fc05800a7e0b35800a7e02cfe83000a7e9683000a7e962ae0029fb8b8ab800a7e0012fe6804bfb6c0097f00093f14024fc360049f888e000b2982d1023df2980003e0002cfe8300012bdc5c66035fe08004bf8ac025fcd0025fc0024fc360127e280127e0b540016c80029f81b8029f92c0053f,
n 142 9 [10,3,133,1,2,9,181,8] 0x3c7e6b1c5c00adfa5a20009bf82d9603c7e88aae00297da00e00297eec01c0052fb42da00297f6c2e8c0052fb58600297e8d860052f80b000f1f66fb000f1e5037000f1e3606e003c780b001e3c5b73000f1e5097000f1fe612e003c780f1f94c16882ca603c7e880adf92c000071f000056fc717000a5f340297c560052f8003c78a00f1e93001e3c1653000e3e15ca60038f80adf92c0038fc192c0038fc1973800e3ee2e5ce0038f80052f9a014be2b00297c001e3c50078f49800f1e02ab802ca60b44078fca602b7e4b00015bf03700000fc5b0ee035fe5ce0014be2b00a5f3400a5f00078f0d803c78a003c782c45c00167b001c7c001683,
n 142 9 [10,3,133,1,2,9,8,92] 0x155c02c216100b13015bf01600097ee8e05f180097e16d0b6800c9fdb0bbb00193ed1c700193f7638e00327dac300193f46c302d81b80082f1b0370020bc0580082fb35bb300105e57580082f737580082f284b80082ff30970020bc004bf00023c00004bf02e2c0008f0012fc06bfc102e2c16081695c00327cd00c9f1580193e00105e280417a4c0082f01600023e0c9600023e0dd1c0004785774700011f06080011e0b040008f000c9f340327c560064f8004178a0105e930020bc55702d92c5be8b7d16d0c0012fdd1c012fd6d8c004bf000c63c163301aff0400327c560193e680193e00105e1b0082f140082f16d0c00168b00023c001683,
n 142 9 [10,3,0,584,1,2,8] 0x5b4004fc0019fdd8009f80d1796382c00abc00117d98015780022f284b80022ff309702f3f344ae100f03c4afc60345e58e00067e68019f927c302f3f340008bc50022f24fd60889e282cd60034f92b9ac0069f00033f3400cfdb60034f8001178a0045e1b000d3e909800d3e00020fc0ca60020fe6ca60041f80019f9a0067e2b0020fc0008bc50022f4980083f03040083f0000069f240022f0020fc095ca64ae58e0345e5300033f158019f9a05e7e2b00022f0d801178a0889e1b02570495c6612b80034f8ec01a7c9001a7c0020fc060107e49c8c0083f,
n 142 9 [10,3,0,584,133,1,2,8] 0x2c004fc0019fdd8009f80067e02c00117d98015780022f284b80022ff30970008bc068bca60b2c70594c068bcb1c000cfcd0033f1580067e00045e280117a4c0022f02c201e07817c60345e58e00067e6817860019f8001178a0045e17d6005d37000d3e966b001a7c166b001a7c000cfcd0033f6d80067e00045e28011786c0022f000020fc0069f000107f065300107e15ca60041f80019f9a0067e2b000cfc0008bc50022f4980045e000034f80107e000034f800107e00b2982cb1c068bca600067e2b0033f340033f00022f0d801178a00117820e000b127071705c5c66035fe080034f81b8034f92c0069f0020fc001683,
n 142 9 [252,10,3,0,1,2,8] 0x2da0027e1ddeec004fc035bcb1c160055e14decc00abc000a79425c000a7f984b8eee0b3580037f8b358006fe0003fe6800ffb6c0037f00014f140053c36001bf85c194c000c78572980031e0003fe6800ff8ac0018f00014f140053d2600063f24b00031f064b00063c035bcb1d6d8ca61247d8cb1c035bca60eee2b001ff3477705370d800a78a29b8001bf81b801bf92c0037f00018f41800c7aa000c7806b794c2f8cb1c2f8ca601ade58e0eee6800ff8ac7770537140053d2629b8006fe00000031ec800c7a0c0018f0b0bab666430b337401abf,
n 142 9 [252,10,3,0,133,1,2,8] 0x58009f8001ffbb0013f0007fc0580014fb3002af00029e509700029fe612e000a7806b794c1658e0b29806b79638000ff9a003fe2b0007fc00053c50014f4980029e02c0037f059ac0037f0001ff34007fdb6000ff8000a78a0029e1b00053c0000c7c194c000c78572980031e0003fe6800ff8ac001ff00014f140053d26000a7800006fe0000c7802ca60b2c700d6f298000ff8ac007fcd0007fc00053c360029e280029e083800b001070370037f258006fe000c78002d0601ade530596382ca601ade58e0003fe6800ff8ac001ff00014f140053d26000a78038b92c0000018f00000dfc02ccc8602c01abf,
n 142 9 [252,10,3,0,1,2,9,8] 0x29ff05b2c035bd1058038777bb0070007fc0b68eee05d18eee02c29bd9bec0058a6e2db98537284b80014ff30970016000dfe2cd6002c0037f16dec0037f0001ff34007fdb6001bf8000a78a0029e1b000dfc165300031e15ca6000c781706000c7817900063c0007fcd001ff1580031e00029e2800a7a4c000c7e49600063e0c96000c7802ca60b44035bca6000d5f8b61dc717077715800ff9a3bb829b86c0053c514dc000dfc0dc00dfc96001bf8000c7a0c0063d500063c035bca60b44165300d6f44001ddcd001ff158eee0a6e2800a7a4c537000dfc00000063d90018f4180031e04a5ee820e02cb643,
n 142 9 [1004,10,3,0,1,2,9,8] 0x12fd1004bf65800097e00553eec01c00aa7b5860f9e8d861f380b001fdf66fb001fde575800fef7375800fef284b800feff30970016004ffe2d6e2c009ffa584c009ffc584c013ff00154f340553db6009ff8007f78a01fde1b004ffc0b8300413c0b9b00209f06080104f0013e080209e002a9e680aa78ac0104f000fef1403fbd2600413e6c9600413e0c960082780025fbec012fd10012fc00318f058cc06bfc103e71580aa79a1f38007f786c03fbc5010af0d8009ff81b809ff92c013ff00413c00168300f9c06bfc105b8c1608053fe002a9e680aa78ac3e7000fef1403fbd260215e28027fe00000209e9b0104f4180209e02c10700b24e43,
n 142 10 [10,3,0,133,1,2,9,8] 0x8fc2f8d960097e885b401c0048fdd80380091f6b0c0048fd1b0c0091f05bec00317d9bec0031795d60018bdcdd60018bca12e0018bfcc25c0062f004bf298585b2f442df394c012fd1717042c42978803f0ca7e174dc17170dcde1953c00247cd0091f1580123e000c5e280317a4c0062f059ac2ab83b7f3585574b098557084be13155c00247cd0091f6d80123e000c5e28031786c0062f0088f0653088e15ca6111e0c1088e1077c1111c00247cd0091f1580123e000c5e280317a4c0062f00155c0447004bf456d8ca61293d8d1004bf29800007eb61dc66e2e080048f8ac0247cd00247c0018bc3600c5e2800c5e20e1a1fd0c1649fa0b4a710724e860aae06eaae4b155c111d0688e0ec3c8c447,
n 142 9 [10,3,0,1,2,9,178,8,92] 0xa7e0046fe0137f02c03b7e0060f8e3859ac2c71c216105a8381b9784008fc00c1f35851c26b00008f685b416db0bdb01638f76d6bb1c769ac16d059582cac16d05b68c105d182d94b6365b1b2d9405b5acd6eccad62ad9401616dd6e6139baca11425fcdaf309729a000307c0014fc03b7e00b0029f84ae145a838014fc070ff342db716680c1de2ad86e2c502c004f858009f02f216c9ac004f9c70009f35e471c2c1bf3c000237fc8ac02dfb4016fc5796b29314e50a749e4502c0011e05e5165b43e9277407bfd0c49c00c1f6b31adb1f4d601dbf00237f0b6330ee107719f42e9b5656ab37a56e8a86364317a1b0014fd165bea1a2faa91e446af59,
n 142 9 [10,3,0,1,2,178,8,165] 0x11f816d002a7c0ba300153ed29700153f7652e0054f816d002a7c0b2b002a7c05800f8f7375800f8f2933800f8fb32670009c005800f8f284b800f8ff3097003e3c095c12575070005b2c0307ca3c5802dc600032fe00b9e00153e68054fb6c00a9f000f8f1403e3c3600000cbf800ffe05e4007ff02f93800ffe032fe0cfbe000153e68054f8ac00a9f000f8f1403e3d26001fff24b001ffc02f2480d0e4ae330025726700c1f6580183e0000f8000cbfb8c002a7c560153e680153e001f1e1b00f8f1400f8f0356f2493f47628e481ab78ec001ffd9007ff54007ff
]
def nb66 : Array Node := #[
n 142 10 [10,3,0,1,2,9,178,8] 0x23f14dc95d100008fc2c23b7b2c0307d1111c00547b401c00547dd80380151e0000f80a6e00000f800a8fa30151f460054782df600203ecdf60537280101e5379300101e57580080f737580080f284b80080ff309700203c0307cd641e2d106dbf166b05a20000f8029baab92ba839077b0483bda8382c1000a8f3402a3db6005478004078a0101e1b00203c2f253088e0027ca6223a9b8033f8000a6e00151e6805478ac00a8f00080f140203d26111f24b088e1077c962238060fa249d8ca6127fd8d100c1f2980003e029b800000f820003e3325704002a3c560151e680151e00101e1b0080f140080f0053f2493f4760f43fa48029f8ec111d944754447,
n 142 10 [78,10,3,0,1,2,9,8] 0x8fc95d9607e3e885b401c00507dd80380141e09380141e6f7a300283c16fb000cff66fb000cfe57580067f737580067f284b80067ff30970019fc095d1257358012b824aea0e0b0400283cd00a0f6d80141e000cfe28033f86c0067f0b032984479b298088e029b8005079a0141e2b00283c0019fc50067f498447032584478325888e04ae53257440095c12571984ae00141e2b00a0f3400a0f00067f0d8033f8a0033f838b8edc5c902e2f1d822380d11c9391888e00011f92bb2c0fc7d1111c000283cd00a0f5180141e000cfe28033f9cc0067f02e2f3d84aee2e7b02e2f245370127077095c49c1dc257,
n 142 9 [586,10,3,0,1,2,9,8] 0x23be8808efb2c0011df0064fc04f760064fdac307cf46c30f9c16d8e003b7ecdb1c0076f95d6003b7dcdd6003b7ca12e003b7fcc25c3e70011df440477cd60004e081384c160800f8de0327edb059a001dbe28076f86cddc50ba94c0050fcd94c0050fcd8200287ea080143e00327e680c9f8ac00a1f000edf1403b7d2600287ea4b00143e15c960050f8008ef94c0477d100477c00164f02719823e78207ce2b0193f343e7000edf0d8076f8a033fe1b024ef27cbf4760e53fa4812778ec00287d360143ea80143e008ef8000143e08f9e0806cde04e0802c9e07ce680c9f8ac3e7000edf1403b7c19c067fc5024ef037004eb606e049de480050faa0143e9b00287c03e7,
n 142 9 [10,3,0,1,2,9,181,8,130] 0x38f8011378011ff8009ca6166b02c026fe0047fe095c4f8ca64afc62653002d7805b416560b2b05b416dbb2982eedaa6685b416db0bdb016c3a31351b0da130138016b62b63d9a9acdb1ca5308380a380838051c4c5097f36bcc25ca6bd96c016002753459ac01600001137b431db6f6d3d86c029794014bc36f62800155f00071f02c2b8585702e6c2d36a0e0027c4c0027d41e6c26033ff9a162b9b34067ef140b9b140b0ae7b02c009c0047fe49dd1f76353318fbf4a60293f0011379fb8009bc028e26e9b5656ab37a56e8a86364317a1b43117ebdba22e867b0038f80169b,
n 142 9 [306,10,3,0,1,2,9,8] 0x1c2f29809f8c001c2f002e5f7638e005cbdac307cf46c30f9c16d8e0037fecdb1c006ff95d60037fdcdd60037fca12e0037ffcc25c3e70027fc005af01c2f358005af484c002d7bd84c005af00172f3405cbdb6002d78006ff8a01bfe1b0016bc2e0ca60027fe6ca60027fe0c10013fe0027c10027fc005cbcd0172f158013fe001bfe2806ffa4c004ffcd85cd8009ff830b830027fc0070bca60385e3ee00e17800c37e04e330307f040f9c5602e5e687ce001bfe1b00dff140da7c36000b5e3b005af24005af0009ff41804ffad918013fe002d7800013fe060fe080d57e04e08183f84c0f9cd0172f1580cdde001bfe2806ffa4c0da7c50f9c00027fd06013fe9b0027fc1392769804e5b6996dd,
n 142 9 [10,3,0,1,2,9,130,165] 0x8fc0b6801a5e05d1800d2f694b800d2f2b2970034bc0b6801a5e05d1801a5e02c00557b9b63800aaf2933800aaf93267002abc058028e002abca12e002abfcc25c00aaf02572992b9ac00270001d9f6584ae1477b257718002cd00d2f6d801a5e00155e28055786c00aaf0000767c007ff0171c0b9b001ffc0be4e003ff8006979a01a5e2b0034bc002abc500aaf498007ff9b258007ff0ae4b001ffc03f72571f7095c0767d960003b3e4ce1fb800a3b8c0034bc5601a5e6801a5e00155e1b00aaf1400aaf01471d8a3920cede3b001ffc00169b,
n 142 10 [10,3,0,1,2,9,8,130] 0x47e007ce49c4c171ca6b8e117bf8c5c71f3b400c2f1f395800c2f6be76800c2fbb7cf760030bdac300185f46c30030bc09c04f79403e70013de56c70013df66d8e0027bcaeb0013dee6eb0013de50970013dfe612e07ce1a9bd2007ceaae0b8e535c73582ca64ae1300b5ef608440f7b0982c1000c2f34030bdb6006178004f78a013de1b0027bc005c70088f36084470013e0888e00185e6806178ac00c2f0009ef14027bd26111e6c96111c2b92c4473e71029fd003e724fd05c729ae38fb8b8e01fb83c7f0ee33257040030bc560185e680185e0013de1b009ef14009ef005af242167f4760f5bfa4802d78ec111d3688e0ec7c8c447,
n 142 10 [10,3,0,1,2,9,181,8] 0x557cd638b8eee4ae880aafb2d6f8d128fc6cb0155f4455700173ed00700173f7600e0777680173e777db00173ed61800b9fa36180173e4aefb00109f66fb00213c71701ddc071700109ee60213dcc004279425c00427f984b80109eb6f66b0aaf166b155dddc018fc00001ddcd00b9f6d80173e00109e28042786c0084f0155f299079b442207cd94c95d11c5c01ddd11c95d41c83e426e2ea0e5b098005cf9a0173e2b002e7c00213c50084f4980109e0aae7b557084bf0641c0cf602abe892763298452f63440557ca60001f80eee00e2e137170793e1dc95c2600173e2b00b9f3400b9f00084f0d804278a0042782ab9ed55c45c5570071f54939180c1d9791aa00e3e03,
n 142 10 [79,10,3,0,1,2,9,8] 0x1b8f6592ba24aecb01b8f442da00e00277eec01c004efb58600277e8d86004ef82df60018fecdf60031f824e0031f9f1dcc0031f9425c0031ff984b800c7e0b358aae4ae6b0155c07770009df340277db6004ef80031f8a00c7e1b0018fc06e3ca61736892b94c0095c264aea0e1606130009df340277c56004ef80031f8a00c7e930018fc155c9557258270324095ca64ae880dc794c00003f093877095c00277c56013be68013be000c7e1b0063f140063f05571daab922ab80000f80c0007d50305f0180dc7b2c95d12576580dc7a22ab80004ef9a013bea300277c0018fc50063f39800c7e3bb80182fb212b8000fb2060be0300000fc49c1dc257,
n 142 9 [1003,10,3,0,1,2,9,8] 0x9afa2026becb0004d7c008afdd8e380115f6b0c008afd1b0c16cab650030df66b7660061bcaeb094ee6eb094e50970030dfe612e016c00c47c59ac00c47a42600623c8b84c0188f00115f340457db600c47800c378a030de1b00623c004d7d10135f1f7087440b6132d8216c00457cd0115f158303fc9a094e280c37a4c2d80311e005b24004d7cd6026be88026be000dbf96c6607bbe08008af8ac0457cd016af15825386c061bc50000129c0c0fd505bd3540c0fc06009af8000311e07bbe132d825b098036fe0022be6808afb6c05abcd04a714061bc36000025382d8580c16c1380c04a7,
n 142 8 [10,1247,3,0,1,2,9,8] 0xb2f8e2e36585168e3ddc57638ed89ac3a30a8d86d04ad8f67159b639622badcc27375942284bf9b5e612e53526b8b8a2cd698921322e111709a424b6c0d03e16db4b490d837281b86d228194c03e3e165303880c1c89b208184f22b03680c579340d2629ca5ae9303280c9601f1f02c0c90165300f8f80160858cc00b15859a058088be0ceb6285b480ccf81b8001f1f002c07d458d4cc68f54dd1984708238cfa174d1ce561ce6f4560222f86d6c5e8d98c9e8377496303700f8f8016030001bf,
n 142 9 [188,10,3,0,1,2,9,8] 0x547ca605f18002a3e004e7eec71c009cfb5860f9e8d861f380b00159f66d8e002b3caeb00159ee6eb00159e509700159fe612e002c00517c59ac00517a584c00517c584c00a2f00139f3404e7db6005178005678a0159e1b00028bc0008f0151f2980008f030400047e4100023c004e7cd0139f1580011e00159e280567a4c000478192c0008f00a2f2580011e002a3e530151f1f700547c0062ff058cc113bc103e715809cf9a1f380056786c02b3c50214f0d80051781b8051792c00a2f00008f0180047aa0000478000145e009bf82c10584c113bc103e73404e7d761f38005678a0159e1b0214f140028bc96000047807ce1649dd00b0d05ee80b,
n 142 9 [188,10,3,0,1,2,9,8,92] 0x5178006fc04dfc26162605802a3e6b05f184d601abbdb617b602c71eedad7638ed6b358746151b0c16ca5b1b2d8d96ca02dad66b76656b15d6e6139baca11425fcdaf309729a000547c0145e0058516130051780273e685b6e2cd002b3c55b0dc58a0008f011278004780cd60008f0b35819c701839136410309e45606d018af2681a4c5394b5d260628160008f02c0006fcb7d2df400037ed6635b63eb5ba330ee107719f42e9b5656ab37a56e8a86364317a1b0028bd165bea1a2faa918188d50000023c2cd600011e0137f0b042c2616080273e685aec2cd002b3c55b0d82c1447d16000547c01127812ffba001bf5b740b,
n 142 9 [10,3,0,1,2,9,92,165] 0x137f0000173c5c702db2c0137f00173c02570017bf4638e002f7da52e002f7f6ca5c00bdf0b6005ef851e8c00bdf05ad94003efb9adb98007df29338007df1b267001f7c5b2800fbe2db98007df284b8007dff3097001f7c257000b9f166b000095c002e7c580027800b9e0017be6805efb6c00bdf0007df1401f7c36003ef812b8e392b9ac2c0c71c2c0c2c0c00b6cb02570004f0a3e42c0c0013c002f7cd00bdf158017be000fbe2803efa4c007df00173c00b604ebe01fb92bad877095c00ebd965b26716fa5b26700fdc5b0ee12b8005ef8ac02f7cd002f7c001f7c3600fbe2800fbe000b9e04ebe2df4005cf044cf54160305aa0899e03,
n 142 9 [1256,10,3,0,1,2,9,8] 0x27be6b013df6580027be0075beec71c01d6f0b63bb851e8c77705933800f5fb3267001ebe575800f5f7375800f5f284b800f5ff30971ddc166b00275f166b004ebc00001ddcd01d6f6d80275e001ebe2807af86c013af0013df1c7013df35804ae147c92b8216c1ddcd01d6f1585e4d000f5f1403d7d2616c013af002d9ec004f7cd6027becb004f7c001b7f2571984ae0eee2b01d6f34777000f5f0d807af8a0895e1b0013af3d809d788b80275e043dea82c060b54087bc06009ef8000275e000eee680eb7b6c777000f5f1403d7c360895e280275e00009ef810f7a0c160305a0c087bc0604bfee96c865b7401b7f,
n 142 10 [10,3,0,1,2,9,8,92] 0x155d6c21a13c2b6260047eb626eeeb6124e105c735ae38347fe3171c0347b40347b400347ed8068fdb000d1ed1c7000d1f7638e001a3dac3000d1f46c3001a3d6ca0157ca00157c6c02af8d800abe2e380055fb300abf6600157caeb000abee6eb000abe5097000abfe612e002af800b8e02ab92b84c2abc584c55700068f3401a3db6003478002af8a00abe1b00157c40e781876ef032da2396cf9c004781a2382e38e3ae39ac95c71c95c10011f909836dfc825b098003479a00d1e2b001a3c00157c50055f49800abe0aae8b557076ff0692e8b5b430d07e86b7d24fd5bea53ada19274305c735ae3843ff63171c03f75b0ee3325704001a3c5600d1e6800d1e000abe1b0055f140055f055745aab83d9fe8aae0011eaad9180c1da791aa0011e03
]
def nb67 : Array Node := #[
n 142 10 [10,3,0,1,2,9,8,165] 0x47e2e384ae0031be8c0637d1800c6f694b800c6fbb2970095c00637d180c6fa30095c00387b98070f73000e1e5267000e1f664ce012b80070f7300e1ee6001c3ca12e001c3fcc25c0070f025755725777705aab82e3b2d71c1a3fc58012b805cf7b2577184ae0018de680637b6c00c6f00070f1401c3c3600387812ba2392b9f38581a2382e3b2d71c22f7cd8012bb8c95c23b7e42c0dc60018de6806378ac00c6f00070f1401c3d2600387802e792c13c19217064b04e064807ee4ae0aa3c3b8012b933ae3b2c5c700fdc95c1e57877095c0031bc56018de68018de000e1e1b0070f140070f005cf2493f4760f6ffa4802e78ec01ffd524e460305aa00ffe03,
n 142 10 [108,10,3,0,1,2,9,8] 0x23f0b680380092fbb0070024bc1270024bcdef460049782df6001b7ecdf60036f824e0036f9f1dcc0036f9425c0036ff984b800dbe0b8e8ae39ac025738bbd92bb8c12700092f34024bdb60049780036f8a00dbe1b001b7c171d15c72980047e09380047e0001fc8581b8c0024bcd0092f1580125e000dbe28036fa4c006df022ef2580023f83258270324171ca6b8e88b8e01fb849c3b84ae00125e2b0092f340092f0006df0d8036f8a0036f838b8edc5c9022ef1d80011f80c008fd502bbf01ae3927cb0171c00024bcd0092f5180125e000dbe28036f9cc006df022ef3d80047ee2e7b022ef240aefd90023f018011fb20577e0300fdc49c1dc0023f,
n 142 11 [10,3,0,1,2,9,8] 0xb8ecb101ffc688680fe365ae3a2b8e00e003f3eec01c007e7b586003f3e8d86007e7ae3bec004d7d9bec004d795d60026bdcdd60026bca12e0026bfcc25c009af5c735d578b44348fc59aeaba510e73e909d577b043487bd84eaba41000fcf3403f3db6007e78004d78a0135e1b0026bd71ca711e6d10d1ff365388e068868ef030623e42613c3f20c4703098007e79a01f9e2b003f3c0026bc5009af4980135eaae4b88f064868df8325c47032571d10d19ec6530d55ec68ae394c345ff466163fc3b821a2bc3b8cc344ff41000fcf15807e79a007e78004d786c026bc50026bd55c90d11fd1d867cfe92aae3b4475434379180c342f91aa88e03
]
def nodesGet (i : Nat) : Option Node :=
 (if i<544 then (if i<272 then (if i<128 then (if i<64 then (if i<32 then (if i<16 then nb0[i]? else nb1[i-16]?) else (if i<48 then nb2[i-32]? else nb3[i-48]?)) else (if i<96 then (if i<80 then nb4[i-64]? else nb5[i-80]?) else (if i<112 then nb6[i-96]? else nb7[i-112]?))) else (if i<192 then (if i<160 then (if i<144 then nb8[i-128]? else nb9[i-144]?) else (if i<176 then nb10[i-160]? else nb11[i-176]?)) else (if i<224 then (if i<208 then nb12[i-192]? else nb13[i-208]?) else (if i<240 then nb14[i-224]? else (if i<256 then nb15[i-240]? else nb16[i-256]?))))) else (if i<400 then (if i<336 then (if i<304 then (if i<288 then nb17[i-272]? else nb18[i-288]?) else (if i<320 then nb19[i-304]? else nb20[i-320]?)) else (if i<368 then (if i<352 then nb21[i-336]? else nb22[i-352]?) else (if i<384 then nb23[i-368]? else nb24[i-384]?))) else (if i<464 then (if i<432 then (if i<416 then nb25[i-400]? else nb26[i-416]?) else (if i<448 then nb27[i-432]? else nb28[i-448]?)) else (if i<496 then (if i<480 then nb29[i-464]? else nb30[i-480]?) else (if i<512 then nb31[i-496]? else (if i<528 then nb32[i-512]? else nb33[i-528]?)))))) else (if i<816 then (if i<672 then (if i<608 then (if i<576 then (if i<560 then nb34[i-544]? else nb35[i-560]?) else (if i<592 then nb36[i-576]? else nb37[i-592]?)) else (if i<640 then (if i<624 then nb38[i-608]? else nb39[i-624]?) else (if i<656 then nb40[i-640]? else nb41[i-656]?))) else (if i<736 then (if i<704 then (if i<688 then nb42[i-672]? else nb43[i-688]?) else (if i<720 then nb44[i-704]? else nb45[i-720]?)) else (if i<768 then (if i<752 then nb46[i-736]? else nb47[i-752]?) else (if i<784 then nb48[i-768]? else (if i<800 then nb49[i-784]? else nb50[i-800]?))))) else (if i<944 then (if i<880 then (if i<848 then (if i<832 then nb51[i-816]? else nb52[i-832]?) else (if i<864 then nb53[i-848]? else nb54[i-864]?)) else (if i<912 then (if i<896 then nb55[i-880]? else nb56[i-896]?) else (if i<928 then nb57[i-912]? else nb58[i-928]?))) else (if i<1008 then (if i<976 then (if i<960 then nb59[i-944]? else nb60[i-960]?) else (if i<992 then nb61[i-976]? else nb62[i-992]?)) else (if i<1040 then (if i<1024 then nb63[i-1008]? else nb64[i-1024]?) else (if i<1056 then nb65[i-1040]? else (if i<1072 then nb66[i-1056]? else nb67[i-1072]?)))))))
def viewCount : Nat := 143
def nodeCount : Nat := 1075
def rootViewId : Nat := 142

def fastViews : Fast.Table View := ⟨viewCount,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨nodeCount,nodesGet⟩
abbrev cr := Fast.checkRootAt labelAt fastViews fastNodes
abbrev ck := Fast.checkNodeAt labelAt fastViews fastNodes
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr0 : Fast.passBlock cr 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr16 : Fast.passBlock cr 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr32 : Fast.passBlock cr 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr48 : Fast.passBlock cr 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr64 : Fast.passBlock cr 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr80 : Fast.passBlock cr 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr96 : Fast.passBlock cr 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr112 : Fast.passBlock cr 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cr128 : Fast.passBlock cr 128 15 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn0 : Fast.passBlock ck 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn16 : Fast.passBlock ck 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn32 : Fast.passBlock ck 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn48 : Fast.passBlock ck 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn64 : Fast.passBlock ck 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn80 : Fast.passBlock ck 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn96 : Fast.passBlock ck 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn112 : Fast.passBlock ck 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn128 : Fast.passBlock ck 128 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn144 : Fast.passBlock ck 144 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn160 : Fast.passBlock ck 160 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn176 : Fast.passBlock ck 176 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn192 : Fast.passBlock ck 192 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn208 : Fast.passBlock ck 208 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn224 : Fast.passBlock ck 224 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn240 : Fast.passBlock ck 240 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn256 : Fast.passBlock ck 256 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn272 : Fast.passBlock ck 272 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn288 : Fast.passBlock ck 288 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn304 : Fast.passBlock ck 304 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn320 : Fast.passBlock ck 320 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn336 : Fast.passBlock ck 336 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn352 : Fast.passBlock ck 352 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn368 : Fast.passBlock ck 368 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn384 : Fast.passBlock ck 384 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn400 : Fast.passBlock ck 400 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn416 : Fast.passBlock ck 416 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn432 : Fast.passBlock ck 432 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn448 : Fast.passBlock ck 448 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn464 : Fast.passBlock ck 464 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn480 : Fast.passBlock ck 480 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn496 : Fast.passBlock ck 496 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn512 : Fast.passBlock ck 512 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn528 : Fast.passBlock ck 528 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn544 : Fast.passBlock ck 544 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn560 : Fast.passBlock ck 560 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn576 : Fast.passBlock ck 576 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn592 : Fast.passBlock ck 592 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn608 : Fast.passBlock ck 608 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn624 : Fast.passBlock ck 624 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn640 : Fast.passBlock ck 640 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn656 : Fast.passBlock ck 656 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn672 : Fast.passBlock ck 672 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn688 : Fast.passBlock ck 688 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn704 : Fast.passBlock ck 704 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn720 : Fast.passBlock ck 720 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn736 : Fast.passBlock ck 736 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn752 : Fast.passBlock ck 752 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn768 : Fast.passBlock ck 768 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn784 : Fast.passBlock ck 784 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn800 : Fast.passBlock ck 800 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn816 : Fast.passBlock ck 816 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn832 : Fast.passBlock ck 832 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn848 : Fast.passBlock ck 848 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn864 : Fast.passBlock ck 864 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn880 : Fast.passBlock ck 880 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn896 : Fast.passBlock ck 896 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn912 : Fast.passBlock ck 912 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn928 : Fast.passBlock ck 928 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn944 : Fast.passBlock ck 944 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn960 : Fast.passBlock ck 960 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn976 : Fast.passBlock ck 976 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn992 : Fast.passBlock ck 992 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1008 : Fast.passBlock ck 1008 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1024 : Fast.passBlock ck 1024 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1040 : Fast.passBlock ck 1040 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1056 : Fast.passBlock ck 1056 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1072 : Fast.passBlock ck 1072 3 = true := by decide +kernel
theorem mr1 : Fast.PassRange cr 0 32 := Fast.rm (Fast.rb cr0) (Fast.rb cr16)
theorem mr2 : Fast.PassRange cr 0 48 := Fast.rm mr1 (Fast.rb cr32)
theorem mr3 : Fast.PassRange cr 0 64 := Fast.rm mr2 (Fast.rb cr48)
theorem mr4 : Fast.PassRange cr 0 80 := Fast.rm mr3 (Fast.rb cr64)
theorem mr5 : Fast.PassRange cr 0 96 := Fast.rm mr4 (Fast.rb cr80)
theorem mr6 : Fast.PassRange cr 0 112 := Fast.rm mr5 (Fast.rb cr96)
theorem mr7 : Fast.PassRange cr 0 128 := Fast.rm mr6 (Fast.rb cr112)
theorem mr8 : Fast.PassRange cr 0 143 := Fast.rm mr7 (Fast.rb cr128)
theorem certifiedRoots : Fast.PassRange cr 0 143 := mr8
theorem mn1 : Fast.PassRange ck 0 32 := Fast.rm (Fast.rb cn0) (Fast.rb cn16)
theorem mn2 : Fast.PassRange ck 0 48 := Fast.rm mn1 (Fast.rb cn32)
theorem mn3 : Fast.PassRange ck 0 64 := Fast.rm mn2 (Fast.rb cn48)
theorem mn4 : Fast.PassRange ck 0 80 := Fast.rm mn3 (Fast.rb cn64)
theorem mn5 : Fast.PassRange ck 0 96 := Fast.rm mn4 (Fast.rb cn80)
theorem mn6 : Fast.PassRange ck 0 112 := Fast.rm mn5 (Fast.rb cn96)
theorem mn7 : Fast.PassRange ck 0 128 := Fast.rm mn6 (Fast.rb cn112)
theorem mn8 : Fast.PassRange ck 0 144 := Fast.rm mn7 (Fast.rb cn128)
theorem mn9 : Fast.PassRange ck 0 160 := Fast.rm mn8 (Fast.rb cn144)
theorem mn10 : Fast.PassRange ck 0 176 := Fast.rm mn9 (Fast.rb cn160)
theorem mn11 : Fast.PassRange ck 0 192 := Fast.rm mn10 (Fast.rb cn176)
theorem mn12 : Fast.PassRange ck 0 208 := Fast.rm mn11 (Fast.rb cn192)
theorem mn13 : Fast.PassRange ck 0 224 := Fast.rm mn12 (Fast.rb cn208)
theorem mn14 : Fast.PassRange ck 0 240 := Fast.rm mn13 (Fast.rb cn224)
theorem mn15 : Fast.PassRange ck 0 256 := Fast.rm mn14 (Fast.rb cn240)
theorem mn16 : Fast.PassRange ck 0 272 := Fast.rm mn15 (Fast.rb cn256)
theorem mn17 : Fast.PassRange ck 0 288 := Fast.rm mn16 (Fast.rb cn272)
theorem mn18 : Fast.PassRange ck 0 304 := Fast.rm mn17 (Fast.rb cn288)
theorem mn19 : Fast.PassRange ck 0 320 := Fast.rm mn18 (Fast.rb cn304)
theorem mn20 : Fast.PassRange ck 0 336 := Fast.rm mn19 (Fast.rb cn320)
theorem mn21 : Fast.PassRange ck 0 352 := Fast.rm mn20 (Fast.rb cn336)
theorem mn22 : Fast.PassRange ck 0 368 := Fast.rm mn21 (Fast.rb cn352)
theorem mn23 : Fast.PassRange ck 0 384 := Fast.rm mn22 (Fast.rb cn368)
theorem mn24 : Fast.PassRange ck 0 400 := Fast.rm mn23 (Fast.rb cn384)
theorem mn25 : Fast.PassRange ck 0 416 := Fast.rm mn24 (Fast.rb cn400)
theorem mn26 : Fast.PassRange ck 0 432 := Fast.rm mn25 (Fast.rb cn416)
theorem mn27 : Fast.PassRange ck 0 448 := Fast.rm mn26 (Fast.rb cn432)
theorem mn28 : Fast.PassRange ck 0 464 := Fast.rm mn27 (Fast.rb cn448)
theorem mn29 : Fast.PassRange ck 0 480 := Fast.rm mn28 (Fast.rb cn464)
theorem mn30 : Fast.PassRange ck 0 496 := Fast.rm mn29 (Fast.rb cn480)
theorem mn31 : Fast.PassRange ck 0 512 := Fast.rm mn30 (Fast.rb cn496)
theorem mn32 : Fast.PassRange ck 0 528 := Fast.rm mn31 (Fast.rb cn512)
theorem mn33 : Fast.PassRange ck 0 544 := Fast.rm mn32 (Fast.rb cn528)
theorem mn34 : Fast.PassRange ck 0 560 := Fast.rm mn33 (Fast.rb cn544)
theorem mn35 : Fast.PassRange ck 0 576 := Fast.rm mn34 (Fast.rb cn560)
theorem mn36 : Fast.PassRange ck 0 592 := Fast.rm mn35 (Fast.rb cn576)
theorem mn37 : Fast.PassRange ck 0 608 := Fast.rm mn36 (Fast.rb cn592)
theorem mn38 : Fast.PassRange ck 0 624 := Fast.rm mn37 (Fast.rb cn608)
theorem mn39 : Fast.PassRange ck 0 640 := Fast.rm mn38 (Fast.rb cn624)
theorem mn40 : Fast.PassRange ck 0 656 := Fast.rm mn39 (Fast.rb cn640)
theorem mn41 : Fast.PassRange ck 0 672 := Fast.rm mn40 (Fast.rb cn656)
theorem mn42 : Fast.PassRange ck 0 688 := Fast.rm mn41 (Fast.rb cn672)
theorem mn43 : Fast.PassRange ck 0 704 := Fast.rm mn42 (Fast.rb cn688)
theorem mn44 : Fast.PassRange ck 0 720 := Fast.rm mn43 (Fast.rb cn704)
theorem mn45 : Fast.PassRange ck 0 736 := Fast.rm mn44 (Fast.rb cn720)
theorem mn46 : Fast.PassRange ck 0 752 := Fast.rm mn45 (Fast.rb cn736)
theorem mn47 : Fast.PassRange ck 0 768 := Fast.rm mn46 (Fast.rb cn752)
theorem mn48 : Fast.PassRange ck 0 784 := Fast.rm mn47 (Fast.rb cn768)
theorem mn49 : Fast.PassRange ck 0 800 := Fast.rm mn48 (Fast.rb cn784)
theorem mn50 : Fast.PassRange ck 0 816 := Fast.rm mn49 (Fast.rb cn800)
theorem mn51 : Fast.PassRange ck 0 832 := Fast.rm mn50 (Fast.rb cn816)
theorem mn52 : Fast.PassRange ck 0 848 := Fast.rm mn51 (Fast.rb cn832)
theorem mn53 : Fast.PassRange ck 0 864 := Fast.rm mn52 (Fast.rb cn848)
theorem mn54 : Fast.PassRange ck 0 880 := Fast.rm mn53 (Fast.rb cn864)
theorem mn55 : Fast.PassRange ck 0 896 := Fast.rm mn54 (Fast.rb cn880)
theorem mn56 : Fast.PassRange ck 0 912 := Fast.rm mn55 (Fast.rb cn896)
theorem mn57 : Fast.PassRange ck 0 928 := Fast.rm mn56 (Fast.rb cn912)
theorem mn58 : Fast.PassRange ck 0 944 := Fast.rm mn57 (Fast.rb cn928)
theorem mn59 : Fast.PassRange ck 0 960 := Fast.rm mn58 (Fast.rb cn944)
theorem mn60 : Fast.PassRange ck 0 976 := Fast.rm mn59 (Fast.rb cn960)
theorem mn61 : Fast.PassRange ck 0 992 := Fast.rm mn60 (Fast.rb cn976)
theorem mn62 : Fast.PassRange ck 0 1008 := Fast.rm mn61 (Fast.rb cn992)
theorem mn63 : Fast.PassRange ck 0 1024 := Fast.rm mn62 (Fast.rb cn1008)
theorem mn64 : Fast.PassRange ck 0 1040 := Fast.rm mn63 (Fast.rb cn1024)
theorem mn65 : Fast.PassRange ck 0 1056 := Fast.rm mn64 (Fast.rb cn1040)
theorem mn66 : Fast.PassRange ck 0 1072 := Fast.rm mn65 (Fast.rb cn1056)
theorem mn67 : Fast.PassRange ck 0 1075 := Fast.rm mn66 (Fast.rb cn1072)
theorem certifiedNodes : Fast.PassRange ck 0 1075 := mn67

end SignedProjection

abbrev W128 := BitVec 128

def pt128 (m : ℕ) : X := fun i : Fin 8 =>
  if i.val < 2 then m.testBit i.val
  else if i.val = 2 then false
  else m.testBit (i.val - 1)

def proj128 (f : F) : W128 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 128 => f (pt128 m.val))).cast
    List.length_ofFn

theorem proj128_getLsbD (f : F) (m : ℕ) :
    (proj128 f).getLsbD m = if m < 128 then f (pt128 m) else false := by
  simp only [proj128, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 128 <;> simp [hm]

def norm128 (w : W128) : W128 := if w[0] then ~~~w else w

theorem norm128_not (w : W128) : norm128 (~~~w) = norm128 w := by
  unfold norm128; cases hw : w[0] <;> simp [hw]

set_option maxRecDepth 32000 in
theorem norm128_const (b : Bool) : norm128 (proj128 (fun _ => b)) = 0 := by
  cases b <;> decide +kernel

theorem norm128_zero : norm128 0 = 0 := by decide
theorem norm128_allOnes : norm128 (BitVec.allOnes 128) = 0 := by decide

theorem signedOps128_zero_bit (a b z : W128) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj128_not (f : F) : proj128 (fun x => !f x) = ~~~(proj128 f) := by
  apply BitVec.eq_of_getLsbD_eq; intro m
  rw [BitVec.getLsbD_not, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm]

theorem proj128_and (a b : F) : proj128 (comb true a b) = proj128 a &&& proj128 b := by
  apply BitVec.eq_of_getLsbD_eq; intro m
  rw [BitVec.getLsbD_and, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

theorem proj128_or (a b : F) : proj128 (comb false a b) = proj128 a ||| proj128 b := by
  apply BitVec.eq_of_getLsbD_eq; intro m
  rw [BitVec.getLsbD_or, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

def Holds128 (S : Finset W128) (w : W128) : Prop :=
  norm128 w = 0 ∨ norm128 w ∈ S

theorem norm128_eq_zero_iff (u : W128) (hu : norm128 u = 0) : u = 0 ∨ u = BitVec.allOnes 128 := by
  unfold norm128 at hu
  cases h : u[0]
  · simp [h] at hu; exact Or.inl hu
  · simp [h] at hu; have := congrArg (~~~ ·) hu; simpa using Or.inr this

theorem holds128_comb (S : Finset W128) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds128 S (proj128 a)) (hb : Holds128 S (proj128 b)) :
    Holds128 S (proj128 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds128 (insert z S) (proj128 (comb t a b)) := by
  have hc : proj128 (comb t a b) = if t then proj128 a &&& proj128 b else proj128 a ||| proj128 b := by
    cases t
    · exact proj128_or a b
    · exact proj128_and a b
  rw [hc]
  generalize hx_def : proj128 a = x at ha ⊢
  generalize hy_def : proj128 b = y at hb ⊢
  rcases ha with hx0 | hxm
  · rcases norm128_eq_zero_iff x hx0 with rfl | rfl
    · left; cases t
      · simp only [Bool.false_eq_true, ite_false]; rw [show (0 : W128) ||| y = y from BitVec.zero_or]; exact hb
      · left; simp only [ite_true]; rw [show (0 : W128) &&& y = 0 from BitVec.zero_and]; exact norm128_zero
    · left; cases t
      · left; simp only [Bool.false_eq_true, ite_false]; rw [BitVec.allOnes_or]; exact norm128_allOnes
      · simp only [ite_true]; rw [BitVec.allOnes_and]; exact hb
  rcases hb with hy0 | hym
  · rcases norm128_eq_zero_iff y hy0 with rfl | rfl
    · left; cases t
      · simp only [Bool.false_eq_true, ite_false]; rw [show x ||| (0 : W128) = x from BitVec.or_zero]; exact Or.inr hxm
      · left; simp only [ite_true]; rw [show x &&& (0 : W128) = 0 from BitVec.and_zero]; exact norm128_zero
    · left; cases t
      · left; simp only [Bool.false_eq_true, ite_false]; rw [BitVec.or_allOnes]; exact norm128_allOnes
      · simp only [ite_true]; rw [BitVec.and_allOnes]; exact Or.inr hxm
  have ex : x = norm128 x ∨ x = ~~~(norm128 x) := by unfold norm128; cases h : x[0] <;> simp
  have ey : y = norm128 y ∨ y = ~~~(norm128 y) := by unfold norm128; cases h : y[0] <;> simp
  generalize hu_eq : norm128 x = u at hxm ex
  generalize hv_eq : norm128 y = v at hym ey
  have hu0 : u[0] = false := hS0 u hxm
  have hv0 : v[0] = false := hS0 v hym
  by_cases huv : u = v
  · left; subst huv
    rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
      simp only [Holds128, Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
        BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
        norm128_not, norm128_zero, norm128_allOnes]
    all_goals first | exact Or.inl trivial | exact Or.inr (by simpa [norm128, hu0] using hxm)
  · right
    refine ⟨u, hxm, v, hym, huv, ?_⟩
    have n_of (z : W128) (hz : z ∈ SignedProjection.signedOps u v) : norm128 z = z := by
      unfold norm128; simp [signedOps128_zero_bit u v z hu0 hv0 hz]
    have step_ok (z : W128) (hz : z ∈ SignedProjection.signedOps u v)
        (heq : norm128 (if t then x &&& y else x ||| y) = z) :
        ∃ z ∈ SignedProjection.signedOps u v, Holds128 (insert z S) (if t then x &&& y else x ||| y) :=
      ⟨z, hz, Or.inr (by simp [heq])⟩
    rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
    · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm128_not]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by rw [BitVec.not_and, BitVec.not_not], norm128_not]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm128_not]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm128_not]; exact n_of _ (by simp [SignedProjection.signedOps]))

theorem holds128_of_av {s : Set F} {S : Finset W128} (hS : ∀ g ∈ s, Holds128 S (proj128 g))
    {f : F} (hf : Av s f) : Holds128 S (proj128 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm128_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj128_not]; simpa [Holds128, norm128_not] using hS u hu

theorem prog_to_build128 {s : Set F} {f : F} {m : ℕ} (p : Prog s f m) :
    ∀ S : Finset W128, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds128 S (proj128 g)) →
      norm128 (proj128 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm128 (proj128 f)) m S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz; exact (holds128_of_av hS h).resolve_left hnz
  | @gate s f a b m tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds128_of_av hS ha
    have hhb := holds128_of_av hS hb
    rcases holds128_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 (fun g hg => by rcases Set.mem_insert_iff.mp hg with rfl | hg; exact h0; exact hS g hg) hnz)
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S)
        (fun w hw => by rcases Finset.mem_insert.mp hw with h | hw; rw [h]; exact signedOps128_zero_bit u v z (hS0 u hu) (hS0 v hv) hz; exact hS0 w hw)
        (fun g hg => by rcases Set.mem_insert_iff.mp hg with rfl | hg; exact h1; rcases hS g hg with h0' | hm'; exact Or.inl h0'; exact Or.inr (Finset.mem_insert_of_mem hm'))
        hnz⟩

def vars128 : List W128 :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#128,
   0xcccccccccccccccccccccccccccccccc#128,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#128,
   0xff00ff00ff00ff00ff00ff00ff00ff00#128,
   0xffff0000ffff0000ffff0000ffff0000#128,
   0xffffffff00000000ffffffff00000000#128,
   0xffffffffffffffff0000000000000000#128]

def dropIdx : Fin 8 := ⟨2, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem target_rs_norm : norm128 (proj128 (rs dropIdx false target)) = 0xfffffffeffffffeefefefefcfeeefaa0#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfffffffeffffffeefefefefcfeeefaa0#128 : W128) &&
      SignedProjection.vk v == 11 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_cap : ¬ CoreSigned.build SignedProjection.signedOps (0xfffffffeffffffeefefefefcfeeefaa0#128 : W128) 11 vars128.toFinset := by
  have shape : rootMatches128 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewId) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewId with
  | none => simp [rootMatches128, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.labelAt SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches128, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low_rs : Low 12 (rs dropIdx false target) := by
  intro m p
  by_contra hlt
  have hb := prog_to_build128 p vars128.toFinset
    (fun u hu => by
      simp only [vars128, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by
      rintro _ ⟨i, rfl⟩
      match i with
      | ⟨0, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨0, by decide⟩)) ∈ vars128.toFinset by decide +kernel)
      | ⟨1, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨1, by decide⟩)) ∈ vars128.toFinset by decide +kernel)
      | ⟨2, _⟩ => exact Or.inl (show norm128 (proj128 (fun x => x ⟨2, by decide⟩)) = 0 by decide +kernel)
      | ⟨3, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨3, by decide⟩)) ∈ vars128.toFinset by decide +kernel)
      | ⟨4, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨4, by decide⟩)) ∈ vars128.toFinset by decide +kernel)
      | ⟨5, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨5, by decide⟩)) ∈ vars128.toFinset by decide +kernel)
      | ⟨6, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨6, by decide⟩)) ∈ vars128.toFinset by decide +kernel)
      | ⟨7, _⟩ => exact Or.inr (show norm128 (proj128 (fun x => x ⟨7, by decide⟩)) ∈ vars128.toFinset by decide +kernel))
    (by rw [target_rs_norm]; decide)
  rw [target_rs_norm] at hb
  exact no_target_cap (SignedProjection.pad_build (by omega) hb)

theorem not_smp_target : ¬ Smp dropIdx false target :=
  good_at 32 0 9 (by decide +kernel)

theorem low_target : Low 13 target :=
  one dropIdx false not_smp_target low_rs

theorem main : ∀ (gates : List Gate) (o : ℕ),
    (∀ g ∈ gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
    (∀ i j : Fin gates.length, (gates.get i).op = .not → (gates.get j).op = .not → i = j) →
    (∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = target x) →
    ∃ (gates' : List Gate) (o' : ℕ),
      (∀ g ∈ gates', (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      gates'.length ≤ gates.length ∧
      ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = target x := by
  intro gates o hlegal _ hev
  by_cases hnot : ∃ g ∈ gates, g.op = .not
  · obtain ⟨g, hg, hop⟩ := hnot
    have hlt : (gates.filter fun g => !isNot g).length < gates.length :=
      (List.length_filter_lt_length_iff_exists (p := fun g => !isNot g)).mpr
        ⟨g, hg, by simp [isNot, hop]⟩
    obtain ⟨m, hm, p⟩ := toProg gates hlegal o
      (List.ofFn fun (i : Fin 8) (x : X) => x i) stock (by
        intro u hu; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu; exact av_mem ⟨i, rfl⟩)
    have e : rd (gates.foldl (fun w g => w ++ [gv w g])
        (List.ofFn fun (i : Fin 8) (x : X) => x i)) o = target := by
      funext x; rw [← hev x, rd, fold_eval, List.map_ofFn]; rfl
    rw [e] at p
    have hlow := low_target m p
    have hwlen : witness_gates.length = 14 := rfl
    exact ⟨witness_gates, 21, witness_mono, by omega, witness_eval⟩
  · refine ⟨gates, o, ?_, le_rfl, hev⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hlegal g hg
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hnot ⟨g, hg, h⟩).elim

end PEqualNP.Outside.L_meta_120946_aux

theorem PEqualNP.Outside.L_meta_120946 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 0, 4, 3, 4, 0, 5, 1, 5, 2, 5, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) :=
  PEqualNP.Outside.L_meta_120946_aux.main
