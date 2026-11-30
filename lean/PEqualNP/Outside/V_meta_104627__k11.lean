import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104627__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (340282366919894914936409795712417529856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [12, 4]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [14, 16]⟩], 17⟩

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
abbrev View := Word × Fin 128 × Word × List Word × Nat × (Nat → Nat)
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
def wb0 : Array (BitVec 128) := #[0xaaaa0000aaaa0000aaaa0000aaaa0000,0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,0xaaaaaaaaaaaaaaaa0000000000000000,0xaaaaaaaa00000000aaaaaaaa00000000,0xaa00aa00aa00aa00aa00aa00aa00aa00,0x88888888888888888888888888888888,0xa0a00000a0a00000a0a00000a0a00000,0xaa000000aa000000aa000000aa000000,0xaaaa0000aaaa00000000000000000000,0xaaaa000000000000aaaa000000000000,0x88880000888800008888000088880000,0xaaaaaaaaaaaaaaaaaaaaaaaa00000000,0x88008800880088008800880088008800,0x88888888888888880000000000000000,0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00,0x80808080808080808080808080808080,0xaaaaaaaa88008800aaaaaaaa88008800,0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00,0xaaaaaaaa00000000aa00aa00,0x80808080808080800000000000000000,0x80800000808000000808000008080000,0x80808080000000000808080800000000,0x80008000800080000800080008000800,0xaaaa0000a0a00000aaaa0000a0a00000,0xaaaaaaaa88888888aaaaaaaa00000000,0xa000a000a000a000a000a000a000a000,0xaaaaaaaaaa00aa00,0x2800000028002800000028000000,0xaaaaaaaa00000000,0x2828000000002828000000000000,0x88888888000000008888888800000000,0xa0a0a0a000000000a0a0a0a000000000]
def wb1 : Array (BitVec 128) := #[0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00,0xa0a0a0a0a0a0a0a00000000000000000,0x22aa22aa22aa22aa0000000000000000,0xaaaaaaaa0000000000000000,0x2828000028280000000000000000,0xaa00aa00aa00aa00,0x2020000020202020000020200000,0x88880000888800000000000000000000,0xa0a0a0a0a0a0a0a0,0x888888880000000088888888,0xaaaaaaaa00000000aaaaaaaaa0a0a0a0,0x8000000080000000800000008000000,0x200000002000000020000000200000,0xaa00aa0000000000aa00aa00,0xaaaa0000aaaa0000aaaa0000aa000000,0xaaaaaaaaaaaaaaaa00aa00aa00000000,0xaaaa0000aaaa0000aaaa000000000000,0x88000000880000008800000088000000,0xaaaa0000aaaa0000a0a00000a0a00000,0xaaaa0000aaaa0000aa000000aa000000,0x800080008000800000000000000000,0xaa00aa00aa00aa00aa00aa00000000,0xaa00aa0000000000aa00aa00000000,0xaaaa0000aa000000aaaa0000aa000000,0x88888888880088008888888888008800,0x808080800000000000000000,0xaaa00000aaa00000aaa00000aaa00000,0xaaaaaaaaaaaaaaaaa0a0a0a000000000,0x28000000280000002800000028000000,0x2200220022002200aa00aa00aa00aa00,0x28002800000000002800280000000000,0x808080808080808000000000]
def wb2 : Array (BitVec 128) := #[0xaaa0aaa0aa00aa00,0x808000000000000080800000,0x2000800020008000200080002000800,0x828200008282000000000000,0x8080000080800000000000000000000,0x28002800280028000000000000000000,0x20002000200020000000000000000000,0x820082008200820000000000,0x8080000000000000808000000000000,0x2020808020208080000000000000000,0x88888888888888888800880088008800,0x888800000000000000000000,0xa0a0a0a000000000a0a0a0a0,0x2020000020200000,0xaa00aa00aa00aa00aa00aa0000000000,0x2020808000000000202080800000000,0xa000a000a000a000a000a000a000a0,0xaaaaaaaa00000000aa00aa0000000000,0x80008000000000000800080000000000,0x80800000000000000808000000000000,0x80000000800000000800000008000000,0x8080000080800000000000000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00,0x88888888888888888888888800000000,0xaaaaaaaaaaaaaaaa00000000aa00aa00,0xaaaaaaaa00000000aaaaaaaaaa00aa00,0xaaaaaaaa88008800,0x8000200080002000000000000000000,0x828282820000000000000000,0x80008000008000800000000000000000,0x20202020202020202020202020202020,0x80000000008000000800000000080000]
def wb3 : Array (BitVec 128) := #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x880000000000000022000000,0x8000008000000000800000800000000,0x8080000080800000808000008080000,0x888800000000000088880000,0x8080000080800000,0x800000008000800000008000000,0x22222222000000002222222200000000,0xaaaa0000a0a00000,0x2222222222aa22aa0000000000000000,0x800080000000000800080000000000,0x8080000000000808000000000000,0x8080000000000000202000000000000,0x8800000088000000,0x20002000200020002000200020002000,0x800080000000000080008000000000,0xa8a80000a8a80000a0a00000a0a00000,0x8000200000000000800020000000000,0x8000000080000000200000002000000,0x2200000022000000,0x20000000200000000020000000200000,0x800080000000000080008000,0xa0a0a0a0a0a0a0a0a0a0a0a0a000a000,0x80800000000080800000000000000000,0xaaaaaaaa88888888aaaaaaaa88008800,0x88000000880000002200000022000000,0x2800000028000000,0x80800000808000002020000020200000,0x8888000000000000,0x2020000020200000202000002020000,0x80000080000000000800000800000000,0x808000000000000020200000]
def wb4 : Array (BitVec 128) := #[0x808000008080000000000000000,0x808000000000808000000000000,0x220000000000000022000000000000,0x220000002200000000000000000000,0x20002000000000000200020000000000,0xaa00aa00aaaaaaaaaa00aa00aa00aa00,0x8000000080000800000008000000,0x8080000000008080000000000000000,0x22222222222222220000000000000000,0x808000000808000000000000,0x20002000000000000020002000000000,0x202000000000000020200000000000,0x88880000000000008888000000000000,0x200020002000200000000000000000,0x80000080800000800000000000000000,0x22220000222200002222000022220000,0x20000000200000000200000002000000,0x880000000000000088000000,0x88880000000000002222000000000000,0x2828000000000000,0x88808880880088008880888088008800,0x22aa22aa22aa22aa22aa22aa00000000,0x888888880000000088008800,0xa8a00000a8a00000a8a00000a8a00000,0xaaaaaaaaa000a000aaaaaaaaa000a000,0xaaaa000088880000aaaa000000000000,0xaaaa000088000000aaaa000088000000,0x200020000000000020002000000000,0x22002200220022002200220022002200,0xaa00aa00aa00aa00aaaaaaaaaa00aa00,0xaaaaaaaaaa00aa00aa00aa00aa00aa00,0xaa00aa00]
def wb5 : Array (BitVec 128) := #[0x2222000000000000,0xa0a00000a0a00000a0a00000a000000,0x8000000000008000800000000000800,0x202000002020000000000000000000,0x80800000808000008080000080800000,0x80000000000080000800000000000800,0x800000008000000080000000800000,0x800000008000000800000008000000,0x800080000800080000000000,0x8000008080000080000000000000000,0xaa000000a0000000aa000000a00000,0xa0a00000a0a000000000000000000000,0x808000008000808000008000000,0xa8a8000000000000a0a00000,0x80800000000000008080000,0xa0a0000080000000a0a000008000000,0xffffffff00000000ffffffff00000000,0xa8a0000000000000a8a00000,0xa0a00000a0a00000000000000000,0x88888888888888880000000000880088,0x2020808020208080202080802020808,0xaaaaaaaa00aa00aaaa00aa0000000000,0x200020000000000020002000,0xaaaaaaaaaa00aa0000aa00aa00000000,0x8200820000000000,0x820082000000000000000000,0xa0a0a0a000000000a0a00000,0xaa000000aa000000aa000000000000,0xaaaa0000aaa00000aaaa0000aaa00000,0xaaaa000000000000aaa00000,0x808000008000800000000000000,0xaaa00000aaa00000]
def wb6 : Array (BitVec 128) := #[0xaa00aa00aa00aa00aa00aa00,0x808000008080808000008080000,0xaaaa000000000000a0a00000,0x88880000888800002222000022220000,0xaa00aa00aa00aa0000000000000000,0xa0a0a0a0a0a00000a0a0a0a000000000,0x88880000888000002220000020000000,0xaaaa0000aaaa0000aaaa0000a0a00000,0xa0a00000a0a00000a0000000a000000,0xaaaa0000aaaa0000aaa00000aaa00000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2820000020202820000020200000,0xaaaa0000a8a00000aaaa0000a8a00000,0xfffffffffca0cc00ffa00000f0000000,0x808000008080000,0x808080008280000000000000,0x8080000080800808000008080000,0x28002800280028002800280028002800,0x88008800aa00aa00aa00aa00,0xaaaaaaaaa8a08800aaa00000a0000000,0x808080800000000,0xa0a0000080800000a0a000000000000,0x28002800200020002800280020002000,0xa8a0a8a088008800a8a0a8a088008800,0xa0a00000a0000000a0a00000a000000,0xa0a00000a0a00000a0a000000000000,0xaaaa0000aaa00000,0x80808080800080000808080808000800,0x202000002000000020000000000000,0x2800000000002800000000000000,0x20002000200020000200020002000200,0xa0a0a0a0]
def wb7 : Array (BitVec 128) := #[0x28000000000028000000000000,0x800080008000800800080008000800,0x808080800000000080808080,0x2828000028282800000000000000,0xaa000000aa000000a0000000a00000,0x800080008000800,0x80808000808080000808080008080800,0xffffffffffffffff0000000000000000,0xaaaaaaaaaaaaaaaaaaaaaaaaa000a000,0x88888888888888888888888888008800,0x88880000888000008880000080000000,0x22222222202000002220000020000000,0xaa000000aa000000aa000000a00000,0xaaaaaaaa22002200aaaaaaaaaa00aa00,0xaaaaaaaa222222220000000000000000,0xaa00aa0022002200aa00aa0022002200,0x8800880088008800aaaaaaaa88008800,0xa2aaa2aa22aa22aaa0a0a0a000000000,0xaaaaaaaaaaaaaaaaaaaaaaaa88008800,0xaaaaaaaa880088000a0a0a0a08000800,0xaaaaaaaa88008800aaaaaaaaa8a0a8a0,0x20a020a00000000020a020a0,0x2222222222002200aaaaaaaaaa00aa00,0x828282828282828200000000,0xaa00aa00aa00aa000000000000000000,0x28002800280008002800000020000000,0x8080000080000000800000000000000,0xa0a0a0a080808080a0a0a0a000000000,0xa000a000aaaaaaaaa000a000a000a000,0xaaaaaaaa22aa22aaaaaaaaaa00000000,0x80808080808080800808080808080808,0xa0a0a0a080008000a0a0a0a080008000]
def wb8 : Array (BitVec 128) := #[0xcccccccccccccccccccccccccccccccc,0x2828000028002828000028000000,0x200020002000200020002000200020,0xa0a0a0a0a0a08000a0a00000a0000000,0xaaaaaaaaaa00aa000000000000000000,0x20002000200020000020002000200020,0x8080000000008080808000000000808,0x8800880088008800a8a0a8a0a8a0a8a0,0x8080000080000800000000000000,0x80800000000080000800000000000000,0xa000a00aa00aa000a000a00aa00aa00,0xaa00aa00aa00aa00aa00aaaa00aa00,0xa0a0a0a0a0a0a0a0a0a0a0a000000000,0xaaaaaaaa000000000000000000000000,0xaaaa0000aaaa0000aaaa0000,0xaaaaaaaa00aa00aaaaaaaaaa00000000,0x220022002200220022002200aa00aa00,0xaa00aa0000000000aa00aa0000000000,0xaaaaaaaaaaaaaaaaaa00aa0000000000,0xa000a0a0a0a0a000a000a0a0a0a0a0,0x888888880000000008080808,0xaa00aa00aa00aa00aaa0aaa0aaa0aaa0,0xaa00aa0000000000aaa0aaa0,0xaaa0aaa0aaa0aaa0aa00aa00aa00aa00,0x88888888888888888080808000000000,0xaaa0aaa000000000aa00aa00,0xaaa0aaa0aa00aa000000000000000000,0xaaaaaaaaaa00aa00aaaaaaaa00000000,0x222a222a22aa22aa0000000000000000,0x88888888888888880088008800000000,0xaaa0aaa0aaa0aaa0aaa0aaa00000000,0xaaaaaaaaaaaaaaaaa000a000a000a000]
def wb9 : Array (BitVec 128) := #[0xaaaaaaaa00000000a000a000,0xaaaaaaaaa000a000,0x88aa88aa8888888800aa00aa00000000,0xa8a8a8a888888888a0a0a0a000000000,0xaa00aa0088008800aa00aa00000000,0xaaaaaaaaaa88aa88aaaaaaaaaa00aa00,0x2020202000000000a0a0a0a0,0xa0a0a0a0a0a0a0a0a0a0a0a0,0xaaaa0000a8a00000aaa00000a0000000,0x22222222222222222222222222222222,0xff00ff00ff00ff00ff00ff00ff00ff00,0x80800000000080800808000000000808,0x80808080808000000808080808080000,0xaaaa000000000000aa000000,0xaaaaaaaaa0a0a0a0aaaaaaaa00000000,0x20002000200000000200000000000000,0x20002000200000000020000000000000,0x8888888888008800,0x8880000080000000,0x220000002000000020000000000000,0x8000200080000000800000000000000,0x2220000020000000,0x2000000020000000200000002000000,0x200020002000000020000000000000,0x880088008800880088008800000000,0x8000008080000080800000808000008,0x808080800808080800000000,0x202000002020000020200000202000,0x8080000080000000200000000000000,0x2020808000008000200000000000000,0x808080000000000080000000,0x800080008000000080000000000000]
def wb10 : Array (BitVec 128) := #[0xaaaa0000a8a80000aaaa0000a0a00000,0x80008000008000000800000000000000,0xaaa0000000000000aaa00000,0x8000200080002000800020008000200,0x888800000000000022220000,0x8888000088880000,0x8000008080000000800000000000000,0x800080008000000800000000000000,0x80000080800000000800000000000000,0x80000080800000800800000808000008,0x2828000028282828000028280000,0xffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffff,0x888000000000000020000000,0xaaaa0000aa000000,0x2828000008002820000020000000,0x808080000800000000000000,0x28000000000028000000,0x80008000008000800800080000080008,0x2222000022220000,0x800000008000000080000000800,0x2828000028280000,0xa0a00000a0a00000,0x2820000020000000,0x2828000028000000,0x8080000000008000800000000000000,0x8080000080800000202000002020000,0x888000000000000080000000,0x80808080808080000800000000000000,0x220000002200000022000000220000,0x22aa22aa22aa22aa20a020a000000000,0xa0a0a0a0a0a0a0a0a0a00000a0a00000]
def wb11 : Array (BitVec 128) := #[0x800080008000800080008000800080,0x88888888888088008880000080000000]
def wordsGet (i : Nat) : Option (BitVec 128) :=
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
   if i<320 then
    wb9[(i-288)]?
   else
    if i<352 then
     wb10[(i-320)]?
    else
     wb11[(i-352)]?
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121,125]
def lb1 : Array Nat := #[129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249,253]
def lb2 : Array Nat := #[257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377,381]
def lb3 : Array Nat := #[385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,501,505,509]
def lb4 : Array Nat := #[513,517,521,525,529,533,537,541,545,549,553,557,561,565,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633,637]
def lb5 : Array Nat := #[641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,705,709,713,717,721,725,729,733,737,741,745,749,753,757,761,765]
def lb6 : Array Nat := #[769,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,861,865,869,873,877,881,885,889,893]
def lb7 : Array Nat := #[897,901,905,909,913,917,921,925,929,933,937,941,945,949,953,957,961,965,969,973,977,981,985,989,993,997,1001,1005,1009,1013,1017,1021]
def lb8 : Array Nat := #[1025,1029,1033,1037,1041,1045,1049,1053,1057,1061,1065,1069,1073,1077,1081,1085,1089,1093,1097,1101,1105,1109,1113,1117,1121,1125,1129,1133,1137,1141,1145,1149]
def lb9 : Array Nat := #[1153,1157,1161,1165,1169,1173,1177,1181,1185,1189,1193,1197,1201,1205,1209,1213,1217,1221,1225,1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273,1277]
def lb10 : Array Nat := #[1281,1285,1289,1293,1297,1301,1305,1309,1313,1317,1321,1325,1329,1333,1337,1341,1345,1349,1353,1357,1361,1365,1369,1373,1377,1381,1385,1389,1393,1397,1401,1405]
def lb11 : Array Nat := #[1409,1413,1417,1421,1425,1429,1433,1437,1441,1445,1449,1453,1457,4098,4102,4106,4110,4114,4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170]
def lb12 : Array Nat := #[4174,4178,4182,4186,4190,4194,4198,4206,4210,4214,4218,4222,4226,4230,4234,4238,14384,14388,14392,14396,14416,14420,14424,14428,14432,14436,14440,14444,14900,14908,14916,14932]
def lb13 : Array Nat := #[14940,14948,14956,14960,14996,15012,15020,15028,15044,15116,15124,15140,15156,15172,15204,15932,15964,15972,15980,15992,16020,16036,16052,16060,16068,16076,16180,27204,27212,27220,27228,27236]
def lb14 : Array Nat := #[27244,27284,27292,27316,27324,27332,27340,27344,27404,27412,27460,28252,28316,28348,28356,28364,28376,28444,28484,28492,29252,29260,29284,29292,29348,29356,29364,29372,29380,29388,29408,29476]
def lb15 : Array Nat := #[29508,29540,30252,30284,30316,30348,30372,30380,30388,30396,30412,30440,30564,31472,31540,31556,32612,37928,38176,38412,38428,38436,38444,38452,38460,38476,38500,38508,38540,38572,38580,38588]
def lb16 : Array Nat := #[38660,38668,38684,38692,38696,38708,38756,40476,40492,40508,40556,40620,40636,40732,40740,40756,40760,43596,43604,43612,43620,43716,43796,43804,43828,43844,43852,43856,43876,44620,44628,44636]
def lb17 : Array Nat := #[44652,44748,44828,44876,44888,46668,46692,46700,46860,46884,46924,46948,46952,47700,47708,47716,47812,47924,47972,47984,48748,48924,49016,49796,49804,49820,49828,49836,49924,49932,49940,49948]
def lb18 : Array Nat := #[49956,49972,50048,50828,50860,50884,50892,50956,51012,51044,51740,51844,51860,51868,51892,51900,51988,51996,52020,52876,52892,52908,52940,53020,53144,53796,53892,53924,53932,54020,54052,54924]
def lb19 : Array Nat := #[54956,54964,55092,55956,55972,55988,55996,56116,57004,57020,57116,58052,58060,58180,58188,58212,58304,59076,59084,59148,59212,61132,61212,62308,4259966,4259978,4325506,4329570,4329602,4391038,4391050,4395134]
def lb20 : Array Nat := #[4395138,4395142,4395146,4399202,4399234,4456574,4456578,4460670,4460674,4460678,4464770,4468862,4468866,4468870,5308514,5308542,5374050,5378146,5439586,5439614,5439626,5443682,5443710,5443718,5443722,5447778,5447782,5447810,5505150,5509246,5509254,5509258]
def lb21 : Array Nat := #[5513346,5517438,5517442,5517446,5517450,6357090,6357118,6357130,6422626,6426722,6426754,6488162,6488190,6488194,6488202,6492258,6492286,6492290,6492294,6492298,6496354,6496386,6553726,6553738,6557822,6557826,6557830,6557834,6561922,6566014,6566018,6566022]
def lb22 : Array Nat := #[6566026,7405666,7405694,7471202,7475298,7536738,7536766,7540834,7540862,7540870,7540874,7544930,7544934,7544962,7602302,7606398,7606406,7606410,7610498,7614590,7614594,7614598,7614602,4429385858,4430438530,4430504066,4430508162,4431483010,4431548546,4431552642,4431556738,4432535682]
def lb23 : Array Nat := #[4500619394,4500750466,4563603586,4564656258,4564721794,4564725890,4565700738,4565766274,4565774466,4566753410,4631761022,4631761030,4631765122,4631826558,4631826566,4631830658,4631834750,4631834754,4631834758,4635951230,4636016766,4636029054,4644208766,4644405374,4644409470,4645257342,4648403070,4648534142,4648538238,4649451646,4649582718,4649586814]
def lb24 : Array Nat := #[4650635390,5575553150,5576593534,5576601726,5577441406,5577572478,5578555522,5578686594,5579743362,5580718210,5580791938,5637279842,5637349474,5641470050,5641535586,5641543778,5642588286,5643636862,5643710602,5645598818,5645664386,5645729890,5645733986,5645733994,5645795458,5646786690,5647827074,5647835266,5649793122,5649858658,5649858690,5649862754]
def lb25 : Array Nat := #[5649989762,5650976894,5652021378,5653074046,5708644478,5708644490,5708710014,5708722302,5708722310,5710807166,5710819454,5710819462,5711868030,5711868042,5712842882,5712908418,5712916610,5715005570,5715013762,5716062338,5716902014,5716967554,5716971650,5717098622,5717098626,5717102718,5717102722,5717106818,5719195774,5719199870,5719199874,5719199878]
def lb26 : Array Nat := #[5719203970,5720248446,5720252546,5721096318,5721165954,5721227390,5721231486,5721231490,5721235586,5722144894,5722275966,5722280062,5722284162,5723328638,5723328650,5723332738,5724373118,5724377214,5724381314,6645031042,6645096578,6645100674,6646141058,6648103042,6648234114,6650335358,6653485186,6711021666,6711091298,6715211874,6715211906,6715285602]
def lb27 : Array Nat := #[6715342978,6717374594,6717378686,6719406210,6723600514,6723731586,6778196094,6778269822,6781407358,6781415550,6782386302,6782394498,6782464126,6782464130,6782464134,6784561278,6785609854,6786584706,6786646146,6786658430,6786658434,6786658438,6788677762,6791692414,6792941694,6793990270,6794903682,6795886718,6796017790,6796021886,6797066370,6797070462]
def lb28 : Array Nat := #[6798119038,7726039170,7726170242,7852986502,7853060222,7857254526,7861448834,7864385662,7865634942,7865639042,7866482814,7867531390,7868579966,7868711038,7868715134,7869628542,7869759614,7869763710,7869767810,7870677118,7870808190,7870812286,7871725694,7871856766,7871860862,4828823818366,5845585887330,5854175821922,5918670585986,5918670717058,5918673862786,5922895437954]
def lb29 : Array Nat := #[5922895442050,5922896486530,5922896490626,5923029590146,5923031687298,7018246250626]
def labelsGet (i : Nat) : Option Nat :=
 if i<480 then
  if i<224 then
   if i<96 then
    if i<32 then
     lb0[(i-0)]?
    else
     if i<64 then
      lb1[(i-32)]?
     else
      lb2[(i-64)]?
   else
    if i<160 then
     if i<128 then
      lb3[(i-96)]?
     else
      lb4[(i-128)]?
    else
     if i<192 then
      lb5[(i-160)]?
     else
      lb6[(i-192)]?
  else
   if i<352 then
    if i<288 then
     if i<256 then
      lb7[(i-224)]?
     else
      lb8[(i-256)]?
    else
     if i<320 then
      lb9[(i-288)]?
     else
      lb10[(i-320)]?
   else
    if i<416 then
     if i<384 then
      lb11[(i-352)]?
     else
      lb12[(i-384)]?
    else
     if i<448 then
      lb13[(i-416)]?
     else
      lb14[(i-448)]?
 else
  if i<704 then
   if i<576 then
    if i<512 then
     lb15[(i-480)]?
    else
     if i<544 then
      lb16[(i-512)]?
     else
      lb17[(i-544)]?
   else
    if i<640 then
     if i<608 then
      lb18[(i-576)]?
     else
      lb19[(i-608)]?
    else
     if i<672 then
      lb20[(i-640)]?
     else
      lb21[(i-672)]?
  else
   if i<832 then
    if i<768 then
     if i<736 then
      lb22[(i-704)]?
     else
      lb23[(i-736)]?
    else
     if i<800 then
      lb24[(i-768)]?
     else
      lb25[(i-800)]?
   else
    if i<896 then
     if i<864 then
      lb26[(i-832)]?
     else
      lb27[(i-864)]?
    else
     if i<928 then
      lb28[(i-896)]?
     else
      lb29[(i-928)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 10)) % 1024)).getD 0
def vb0 : Array View := #[
⟨w 339,⟨17,by decide⟩,w 309,[w 77,w 115,w 160],3,hints 0x1a167da36f5a167da3⟩,
⟨w 258,⟨5,by decide⟩,w 311,[w 44,w 155,w 141],3,hints 0x5c16f5c7849c16f5c7⟩,
⟨w 226,⟨7,by decide⟩,w 318,[w 117,w 65,w 57],3,hints 0x9b06bdb3825b06bdb3⟩,
⟨w 349,⟨17,by decide⟩,w 307,[w 44,w 130,w 131],3,hints 0xdc56f5c7849c56f5c7⟩,
⟨w 99,⟨19,by decide⟩,w 250,[w 43,w 72,w 68],3,hints 0x11ea791eb89dea791eb⟩,
⟨w 222,⟨9,by decide⟩,w 303,[w 144,w 132,w 70],3,hints 0x15d8759de8bdd8759de⟩,
⟨w 323,⟨9,by decide⟩,w 308,[w 43,w 113,w 91],3,hints 0x19e6791eb89de6791eb⟩,
⟨w 100,⟨19,by decide⟩,w 347,[w 65,w 145,w 75],3,hints 0x1db26c1b387db26c1b3⟩,
⟨w 325,⟨19,by decide⟩,w 306,[w 101,w 109,w 124],3,hints 0x21b26c1b372db26c1b3⟩,
⟨w 346,⟨17,by decide⟩,w 316,[w 114,w 108,w 68],3,hints 0x25dc759de899dc759de⟩,
⟨w 193,⟨19,by decide⟩,w 190,[w 102,w 129,w 128],3,hints 0x29ea791eb7edea791eb⟩,
⟨w 352,⟨7,by decide⟩,w 319,[w 166,w 111,w 52],3,hints 0x2dcc72dd087dcc72dd0⟩,
⟨w 341,⟨19,by decide⟩,w 343,[w 77,w 122,w 147],3,hints 0x31a267da36f5a267da3⟩,
⟨w 338,⟨3,by decide⟩,w 321,[w 95,w 82,w 93],3,hints 0x35e778deb875e778deb⟩,
⟨w 313,⟨3,by decide⟩,w 326,[w 43,w 98,w 169],3,hints 0x39e5791eb89de5791eb⟩,
⟨w 324,⟨17,by decide⟩,w 333,[w 127,w 97,w 75],3,hints 0x3da167da3879a167da3⟩,
⟨w 299,⟨3,by decide⟩,w 265,[w 165,w 83,w 119],3,hints 0x41ea789eb821ea789eb⟩,
⟨w 329,⟨3,by decide⟩,w 328,[w 84,w 126,w 142],3,hints 0x45e5791eb8d1e5791eb⟩,
⟨w 225,⟨11,by decide⟩,w 327,[w 167,w 106,w 52],3,hints 0x49e7791eb881e7791eb⟩,
⟨w 314,⟨35,by decide⟩,w 336,[w 168,w 137,w 57],3,hints 0x4dea79deb82dea79deb⟩,
⟨w 208,⟨19,by decide⟩,w 264,[w 134,w 107,w 85],3,hints 0x51ea791eb829ea791eb⟩,
⟨w 262,⟨3,by decide⟩,w 345,[w 162,w 72,w 135],3,hints 0x55ea789eb7d9ea789eb⟩,
⟨w 261,⟨5,by decide⟩,w 304,[w 116,w 138,w 70],3,hints 0x59c16f5c78b5c16f5c7⟩,
⟨w 315,⟨13,by decide⟩,w 220,[w 44,w 139,w 163],3,hints 0x5dc36f5c7849c36f5c7⟩,
⟨w 10,⟨19,by decide⟩,w 234,[w 164,w 49,w 140,w 39],5,hints 0x61b26c1b372db26c1b387db26c1b372db26c1b3⟩,
⟨w 254,⟨3,by decide⟩,w 348,[w 22,w 20,w 21,w 19],5,hints 0x95ea79dea791ea79deb821ea79dea791ea79deb⟩,
⟨w 195,⟨17,by decide⟩,w 198,[w 123,w 121,w 146,w 39],5,hints 0x99a167da36f5a167da3879a167da36f5a167da3⟩,
⟨w 330,⟨19,by decide⟩,w 335,[w 38,w 27,w 29,w 36],5,hints 0xbda267da36f5a267da37eda267da36f5a267da3⟩,
⟨w 209,⟨11,by decide⟩,w 249,[w 110,w 60,w 62,w 69],4,hints 0xc9a2671a3791a2671a3811a2671a3791a2671a3⟩,
⟨w 180,⟨3,by decide⟩,w 317,[w 66,w 125,w 79,w 73],4,hints 0xd5dc765dc759dc765de7d9dc765dc759dc765de⟩,
⟨w 247,⟨33,by decide⟩,w 207,[w 63,w 71,w 67,w 92],4,hints 0xe1ce771ce731d0735d0831ce771ce731d0735d0⟩,
⟨w 5,⟨3,by decide⟩,w 353,[w 15,w 12,w 10,w 30,w 13],7,hints 0x109b26c1b26bdb26c1b372db26c1b26bdb26c1b37d9b26c1b26bdb26c1b372db26c1b26bdb26c1b3⟩
]
def vb1 : Array View := #[
⟨w 0,⟨17,by decide⟩,w 296,[w 10,w 6,w 7,w 9,w 8],7,hints 0x2022b685a267da068da36f5be685a267da068da384a13685a267da068da36f5be685a267da068da3⟩,
⟨w 1,⟨5,by decide⟩,w 259,[w 15,w 25,w 6,w 31,w 33],6,hints 0x21e0f67da06719d68da36f5be67da06719d68da38260f67da06719d68da36f5be67da06719d68da3⟩,
⟨w 297,⟨1,by decide⟩,w 235,[w 94,w 156,w 143,w 103,w 136],6,hints 0x221a167da1671a167da36f5a167da1671a167da3849a167da1671a167da36f5a167da1671a167da3⟩,
⟨w 96,⟨1,by decide⟩,w 211,[w 5,w 1,w 4,w 0,w 3,w 2],9,hints 0x5b203685a267da0685a26719d685a267da068da36f5be685a267da0685a26719d685a267da068da37da03685a267da0685a26719d685a267da068da36f5be685a267da0685a26719d685a267da068da3⟩,
⟨w 332,⟨0,by decide⟩,w 205,[w 96,w 256,w 202,w 298,w 331,w 176,w 231],10,hints 0x63dc77c9c7661996699b6519565997661996699b6419164993661996699b6519565997661996699b6f5c76f9c7661996699b6519565997661996699b6419164993661996699b6519565997661996699b7c5c77c9c7661996699b6519565997661996699b6419164993661996699b6519565997661996699b6f5c76f9c7661996699b6519565997661996699b6419164993661996699b6519565997661996699b⟩
]
def viewsGet (i : Nat) : Option View :=
 if i<32 then
  vb0[(i-0)]?
 else
  vb1[(i-32)]?
def nb0 : Array Node := #[
⟨0,3,[w 77,w 115,w 160],hints 0x67dd667ddc6f5bd771d67719f6f59f685bd685c5759c7715bd715a1759a17159f68da1771a36859f685c5771c5⟩,
⟨1,3,[w 44,w 155,w 141],hints 0x6f64c6f65084a129424c941bd849bd70612706169321b85a12859c1931c1859bd71dc1941c7705bd7061694216⟩,
⟨2,3,[w 117,w 65,w 57],hints 0x6be1f6be228260988a1f889af825af6c2096c20d87e1083609835b087db0835af6cdb0889b36c1af6c20d88a0d⟩,
⟨3,3,[w 44,w 130,w 131],hints 0x6f66b6f66d84a129b66b9b5bd849bd71612716199ae1b86612865c59adc5865bd71dc59b5c7715bd716199b619⟩,
⟨4,3,[w 43,w 72,w 68],hints 0x792727927489e279d2729d1e489de47aa277aa2a9ca2c8aa278a9ea9c9ea8a9e47adea9d1eb7a9e47aa2a9d22a⟩,
⟨5,3,[w 144,w 132,w 70],hints 0x75a6475a678be2f99e6499dd68bdd67622f76231992338c62f8c5d8991d88c5d6779d899dde761d67623199e31⟩,
⟨6,3,[w 43,w 113,w 91],hints 0x7925b7925e89e2797a5b979e489de479a2779a2996e2c8a6278a5e696de68a5e47ade6979eb799e479a2997a29⟩,
⟨7,3,[w 65,w 145,w 75],hints 0x6c2276c22a87e1f8aa278a9b087db06ca1f6ca2389e2488e1f88db289db288db06cdb28a9b36c9b06ca238aa23⟩,
⟨8,3,[w 101,w 109,w 124],hints 0x6c1e46c1ea72dcb7a9e47a9b072db06c9cb6c9cf791d073dcb73db2791b273db06cdb27a9b36c9b06c9cf7a9cf⟩,
⟨9,3,[w 114,w 108,w 68],hints 0x75a7175a7489a269d2719d1d6899d6772267722a9c62c8aa268a9dc9c5dc8a9d6779dc9d1de771d67722a9d22a⟩,
⟨10,3,[w 102,w 129,w 128],hints 0x79246792477edfb91e4691de47ede47a9fb7aa0191a04805fb805ea919ea805e47adea91deb7a9e47aa0191e01⟩,
⟨11,3,[w 166,w 111,w 52],hints 0x72e5472e5787e1f95e5495dcb87dcb7321f732229522488a1f889cc951cc889cb741cc95dd0731cb7322295e22⟩,
⟨12,3,[w 77,w 122,w 147],hints 0x67de467dea6f5bd7a9e47a99f6f59f689bd689c6791c7719bd719a2791a27199f68da27a9a36899f689c67a9c6⟩,
⟨13,3,[w 95,w 82,w 93],hints 0x78e6878e6a8761d9aa689a9e3875e379e1d79e229a22488a1d889e79a1e7889e37ade79a9eb79de379e229aa22⟩,
⟨14,3,[w 43,w 98,w 169],hints 0x792437924789e2791e4391de489de4796277962890e2c8a2278a1e590de58a1e47ade591deb795e47962891e28⟩,
⟨15,3,[w 127,w 97,w 75],hints 0x67e2667e2a87a1e8aa268a99f8799f6861e6862389a2488e1e88da1899a188d9f68da18a9a36859f686238aa23⟩,
⟨16,3,[w 165,w 83,w 119],hints 0x78a7578a76822089da759d9e2821e27aa087aa0d9d61083608835ea9d5ea835e27adea9d9eb7a9e27aa0d9da0d⟩,
⟨17,3,[w 84,w 126,w 142],hints 0x79253792578d23495e5395de48d1e4796347963594e368d6348d5e594de58d5e47ade595deb795e47963595e35⟩,
⟨18,3,[w 167,w 106,w 52],hints 0x79255792578822095e5595de4881e479e2079e229562488a20889e7955e7889e47ade795deb79de479e2295e22⟩,
⟨19,3,[w 168,w 137,w 57],hints 0x79e2179e2282e0b88a21889e782de77aa0b7aa0d886108360b835ea885ea835e77adea889eb7a9e77aa0d88a0d⟩,
⟨20,3,[w 134,w 107,w 85],hints 0x792567925782a0a95e5695de4829e47aa0a7aa0d95a108360a835ea959ea835e47adea95deb7a9e47aa0d95e0d⟩,
⟨21,3,[w 162,w 72,w 135],hints 0x78a7278a737d9f69ce729cde27d9e27a9f67aa019ca04805f6805ea9c9ea805e27adea9cdeb7a9e27aa019ce01⟩,
⟨22,3,[w 116,w 138,w 70],hints 0x6f6636f6678b62d99e6399dbd8b5bd7062d7063198e338c62d8c5c198dc18c5bd71dc199dc7705bd7063199e31⟩,
⟨23,3,[w 44,w 139,w 163],hints 0x6f6656f66784a1299e6599dbd849bd70e1270e189961b86212861c3995c3861bd71dc399dc770dbd70e1899e18⟩,
⟨24,5,[w 164,w 49,w 140,w 39],hints 0x5d1cb9c9cb5d27487e1f5d2749ca745d1cb87dcb5d5b089db05d62a87e1f5d62a89e2a5d5b087db05d1b0791b05d1ea72dcb5d1ea791ea5d1b072db05c5b287db25c62389e245c62387e235c5b289db25c5b272db25c5cf791d05c5cf72dcf5c5b2791b25c5cf6c1b35c5b27a9b35c5b26c1b25c5cf7a9cf⟩,
⟨25,4,[w 84,w 22,w 20,w 21,w 19],hints 0x1e48220b7922482222821e495de488a108420d875e495de48360d8897e8d2088d208792577925779de77a9ea⟩,
⟨25,4,[w 22,w 20,w 230,w 21,w 19],hints 0x1e48220b7920894e0894de495de495de78220a79de479de795e2279dea876087a9e47a9ea95e0d7a9e77a97e⟩,
⟨25,4,[w 82,w 22,w 20,w 21,w 19],hints 0x25882221821e78220a79e2279de788a108420d8820d95d7a79e2279e0d9a2089a208791e479e2279e227a9ea⟩,
⟨25,4,[w 22,w 20,w 21,w 219,w 19],hints 0x20887608875e48220b79257791e78220a79e2279de7889e479de7889ea876087aa0d7a9e47a97a79dea7aa22⟩,
⟨25,4,[w 229,w 22,w 20,w 21,w 19],hints 0x1e487621791e78922279de479de788a108361d792577920d79e2279e0d82208792577925779e2279e227a9ea⟩,
⟨25,4,[w 52,w 22,w 20,w 21,w 19],hints 0x1e48220b791e78220a79de479de788a10821ea791ea7aa5779dea7aa228760895de495de4889e7889e7835ea⟩,
⟨25,4,[w 22,w 83,w 20,w 21,w 19],hints 0x2588220b82e248220a82a2295d7d9d6089d608791e479de77aa10835ea835ea7aa0d835ea7aa0d835ea7aa0d⟩
]
def nb1 : Array Node := #[
⟨25,4,[w 22,w 20,w 21,w 300,w 19],hints 0x21d8221d821e48222179257791e78221d79e2279de479d7d7aa10835ea835ea7aa0d791ea7aa0d79dea7aa0d⟩,
⟨25,4,[w 206,w 22,w 20,w 21,w 19],hints 0x1e48220b7922488a0879257792227aa10835ea791ea7aa0d835ea7aa0d87608792577925779de77aa0d7aa0d⟩,
⟨25,4,[w 85,w 22,w 20,w 21,w 19],hints 0x1e48762179224875e7791e779e577aa0d835ea791ea7aa0d79dea7aa0d8220895de495de4889e7835ea835ea⟩,
⟨25,4,[w 212,w 22,w 20,w 21,w 19],hints 0x25895e0879e08829e7889e779e227aa10835ea835ea7aa0d79dea7aa0d94e08791e479e2279e227aa0d7aa0d⟩,
⟨25,4,[w 57,w 22,w 20,w 21,w 19],hints 0x25894de479e22889e7791e779e227aa0d835ea791ea7aa0d79dea7aa0d8220895de4889e7889e7835ea835ea⟩,
⟨25,5,[w 22,w 20,w 21,w 19],hints 0x91e494de408e57822086025794e0b601e4821e4089e7875e70862282208606228760a605e7821e75f622791e45f5e795de7081e7791e707e2295e22079ea821ea0760d876105fe0d8220d5fdea875ea5ea0d791e45e9ea95dea071ea791ea06e0d95e0d5fa0d79de75f9ea889ea069ea79dea0660d88a0d⟩,
⟨26,5,[w 123,w 121,w 146,w 39],hints 0x5b5bd9c5bd5b67487a1e5b6749c6745b5bd879bd5b59f8999f5b62a87a1e5b62a89a2a5b59f8799f5f19f7599f5f1dc6f5bd5f1dc759dc5f19f6f59f5d9a1879a15da2389a245da2387a235d9a1899a15d9a16f5a15d9c5759c75d9c56f5c55d9a1759a15d9c567da35d9a1771a35d9a167da15d9c5771c5⟩,
⟨27,3,[w 27,w 203,w 29,w 36],hints 0x6f5fb725bd689fb815a2689c7719a267e046a99f67dbd9499f68da3689c6⟩,
⟨27,3,[w 38,w 27,w 29,w 227],hints 0x6f5e4725bd67dea6a99f67dbd7b99f689fb815a2689c7719a268da3689c6⟩,
⟨27,4,[w 38,w 221,w 27,w 29,w 36],hints 0x1bd7edc96f59f811aa67d9f6f6525e5fb0a1fb791bd7a99f689fb815a2689c7719a268da3689c66897709da2⟩,
⟨27,3,[w 172,w 27,w 29,w 36],hints 0x71dfb721c768e466a5a368dc77a9a368a057eda2689c7719a2719a3689a3⟩,
⟨27,3,[w 344,w 38,w 27,w 29],hints 0x791ea7aa04689c6719a2719a2689c66f5bd791fb67d9f7aa0468a05689fb⟩,
⟨27,4,[w 38,w 27,w 29,w 257,w 36],hints 0x1fb0adfb5e5e47edee791bd6f5ea919fb7a99f67de47aa52689fb815a20a9a268977689c6719a2719a2689c6⟩,
⟨27,4,[w 337,w 38,w 27,w 29,w 36],hints 0x1bd7edc96f5ea919fb7a9eb7a9bd689fb815a2689c7719a2719a2689c67ee467ee46791bd67d9f689c6689c6⟩,
⟨27,4,[w 224,w 38,w 27,w 29,w 36],hints 0x1e47edee7919f811aa67deb7919f689fb815a2689c6719a268da3689c6919fb919fb6f5bd7a99f719a2719a2⟩,
⟨27,5,[w 38,w 27,w 29,w 36],hints 0x5e5bd919bd5e6477edfb5e647919c95e5bd7edbd5e59f7ed9f5e60191a045e6017edaa5e59f9199f0b99f7919f0b5ea6f5bd0b1ea791ea0a59f6f59f5dda26b1a25de057edfb5de056b2055dda27eda25dda26f5a25ddc6791c75ddc66f5c65dda2791a25ddc667da35dda27a9a35dda267da25ddc67a9c6⟩,
⟨28,3,[w 60,w 62,w 214,w 69],hints 0x68a047dda29860498a04791a2672047ed9c68da368a05671e86999c⟩,
⟨28,3,[w 182,w 60,w 62,w 69],hints 0x792047f9e4672047ed9c671eb7a19c68a047dda2989a268da3689e8⟩,
⟨28,4,[w 110,w 60,w 62,w 69],hints 0x79260792678120499e607f5e4811e46722767231812048c6277ed9c8119c671e4671e799deb79de469d9c99d9c68a6568a0581204816657dda2811a268a6768831791e40c267989a2791a28159c68da279da36899c68a0579de8⟩,
⟨29,3,[w 310,w 66,w 79,w 73],hints 0x759f67f5d6812048064575a4875a01765f67e9d9759d976606771dc⟩,
⟨29,3,[w 340,w 66,w 79,w 73],hints 0x759f67f5d6772457d9dc779de77249765fa7d9d9819d9765d6805dc⟩,
⟨29,4,[w 66,w 125,w 79,w 73],hints 0x75a4375a477d9f691e437f5d67d9d67666b766067d9f681a6b7e9d97d9d9819d6759d991dd9765d67660691e06771f67720190e04805f6805dc90ddc805d6759dc91ddc771d67720191e01805d9765dc0d1dc771d9772010ce01⟩,
⟨30,3,[w 63,w 185,w 71,w 67],hints 0x779cc735cd831cc77dcc835dc741d0739db739dc839ce73a0e839ce⟩,
⟨30,3,[w 184,w 63,w 71,w 67],hints 0x761cc761cc741d0739db73a10839ce761cc761cc771dc7c1ce831ce⟩,
⟨30,4,[w 63,w 71,w 67,w 92],hints 0x731e1732228320c889e1745cc831cc7720c7720d0de0d8360c835dc0d9dc835d8779dc731cc771d87360d731cd73a0c73a0e7860e83a0c839ce785ce839cc741ce761d0739cc73a0e761db73a0d73a0e771dc83a0d839ce771ce⟩,
⟨31,5,[w 15,w 10,w 30,w 56,w 13,w 74],hints 0x87dea6c1b07ab0f7da01805757a9e47a96f791f67f5e472dcb731af6bdcd6bdf67edaf889af6be016bdcc6ddaf73db26c9cf6c9f67e1b2835b26ca026c9cf73db26bdb26c9e9⟩,
⟨31,5,[w 15,w 12,w 10,w 56,w 13,w 87],hints 0x7d9e472dcb793167f6477f5756bdcc6ddaf6bdfd889af889af6be22791ea7a9787a9fc7f5ea6c1b06bdcc6bdcd6c9cf73db26c9fd7fdb288db26ca236bdb26c9e973db26c9cf⟩,
⟨31,5,[w 15,w 12,w 10,w 30,w 13,w 233],hints 0x87df672dcb791f67f5e4615af6bd7b6bdf67edaf6bdcc6ddaf6c1b07aa01805ea791ea7aa016bdcc6bdcd5bdb26c9716c9f67e1b26c9cf73db26bdb26c9e973db26c9cf⟩,
⟨31,5,[w 305,w 15,w 12,w 10,w 30,w 13],hints 0x7921f91de46be22889af6bdcc6ddaf7aa04805ea791ea7aa016bdcc6bdcd6ca2388db26c9cf73db26bdb26c9e973db26c9cf7d9f672dcb792476be226be226c1b07aa016ca236ca23⟩,
⟨31,6,[w 15,w 12,w 10,w 30,w 56,w 13],hints 0x1757d9f60f21f87c3b7d9f65d61f87de490de45bdf67d83a90dfd791f679178aa5cb7918572daf87daf889f67da2287dfb6bdf66be22616226be916bdaf615af88a91889af791af73291731cc791b76be916bdea7d9ea5e21f87c397d9f67aa1f7a96fb11b07a9856c16f791e47a9787a96f5bd6fa45af6bdea731cc7a9af6be91731cd6ca096ca237d9f688e097e1b27d9b288d6f88db25bdb26c96f6ca235be236c96f6c9cf791cf73d6f73db2791b2a45af6bdb279db26c9af6ca9179de973d6f73db27a9b26c96f6c9cf7a9cf⟩,
⟨31,5,[w 150,w 15,w 12,w 10,w 30,w 13],hints 0x72df690dcb6bdf67edaf6bdcc731af7aa01805ea78dcb7a9cb6bdcc6bdcd6c9f67e1b26c9cf73db26bdb26c9e973db26c9cf7da1f7da43791cb6bdcc6bdcc6c1b0805ea6c9cf6c9cf⟩,
⟨31,6,[w 15,w 12,w 10,w 30,w 13,w 74],hints 0x178abe1f7d9857d9cb0f9cb7916f791e40ede472d6f72dcb981cb91df67da47981fd72df672dcc615cc6be956bdaf615af73295731af89daf889f67da2289dfb6bdf66bdaf72daf73247731cc72db76be476bd75b1db0805856c1757d9f680578805755d644805e47917872dcb0e5e47920172dcb805af6be2a731cc8a9af6be01731cc73d6f73db25c5b26c96f6c9cf5c5cf6ca096ca237d9f688e097e1b27d9b26c9cb6c9cf791cf73dcb73db2791b2a55af6bdb279db26c9af6ca9579de973e0d73db2805b26ca0d6c9cf805cf⟩
]
def nb2 : Array Node := #[
⟨31,5,[w 312,w 15,w 12,w 10,w 30,w 13],hints 0x791f67f5e46bdf67edaf6bdcc6ddaf6c2047d9b06c1e3791b06bdb06c1cc6c9f67e1b26c9cf73db26bdb26c9e96c1b26c9cf87df690df672dcb91de4731af731af7a9b073db273db2⟩,
⟨31,6,[w 15,w 12,w 10,w 30,w 13,w 87],hints 0x16fad1f690d857d975b2dcb91d8572d7590e4391d6f91d6f5bdfd6bd856bdcca65cc73185731afa65af6be726be2290e2288a72889af90daf6be746bdcc91dcc73274731af91daf6c0406c1ea5e1ea7a83b7a9b05e1b06c2606c20190e0180660805b090db06c16f6c1ea91dea7a83a7a9b091db0805af6bdb0731b06c1af6c201731cd6c96f6c9cf5bdcf73d6f73db25bdb26ca546ca2390e2388e5488db290db26ca576c9cf91dcf73e5773db291db2a65af6bdb279db26c9af6ca9979de973db06c1b27a9b26c9b06c9cf7a9cf⟩,
⟨31,7,[w 15,w 12,w 10,w 30,w 13],hints 0x5d5cb90dcb5be477d9f61064790dfd5bdcb7d9cb615af87daf616227d9f66162287dfb615af7d9af615af72daf615cc91dcc615cc72db7615af91daf5d5b07d9b05e20187e040fe017da015d5b087db05bdb0791b05e1ea72dcb0f5ea791ea5bdb072db0616016bdaf615b0731b0615b06bdb061601731cd5bdb2825b25c6237d9f65be23825f85c5b27d9b25bdb272db25bdcf791cf5bdcf72dcf5bdb2791b2615856bdaf615b279db2615b26bdb26158579de95bdcf6c1b05c5b27a9b25bdb26c1b25c5cf7a9cf⟩,
⟨32,6,[w 99,w 6,w 7,w 9,w 8],hints 0x5b5be9adbe5b66d84e135b66d9ade15b5be84dbe5b5a089da05b62a84e135b62a89e2a5b5a084da05c1a0759a05c1dc6f9be5c1dc759dc5c1a06f9a05b5a184da15b61989e1b5b61984e195b5a189da15c5a16f9a15c5c5759c75c5c56f9c55c5a1759a15c1c5681a35c1a1771a35c1a1681a15c1c5771c55b56d89e275b62b84e135b62b89e2b5b56d84e135b62b791e45b56d6f9be5b571791d75b62b6f9be5b5707a9ea5b62b681a05b62b7a9dd5b56d681a061585615a26162b685a2⟩,
⟨32,4,[w 151,w 7,w 9,w 23,w 8],hints 0x68a2784da26fa139b1be759a26821389da0689a068970681be775a071a2b84dc6689a168a2b6f9c671a2b681dd681c6⟩,
⟨32,4,[w 6,w 7,w 9,w 204,w 8],hints 0x84e2b84d6d6fa139b1be759be6821389da08ada068185681be775a068a2784da2685a2689c6719a2681a2689c6⟩,
⟨32,4,[w 177,w 6,w 7,w 9,w 8],hints 0x75a137b1d66821389da0681de775a068a2784da2689c7719a2681a2689c684e2b84e6c6f9be681dd681dd689a1689c6⟩,
⟨32,5,[w 6,w 151,w 7,w 9,w 8],hints 0x6fa6c6fa6e84e139ba6c785be84dbe682276816d84e135b62789da084da0681d6681dd6f9be775d6775a06f9a05b61384e2b9b22b8ae1384d6d9b26c8adbe6f846759d6115be6fa2b759d7615a06822b775dd8ada068185775dd68a136896d89e275b61384da289da2689be68971759d6111be6f9a2759a25c1a0681a2775a2689a068970775dd5b6c1685a28ada2⟩,
⟨32,4,[w 6,w 7,w 154,w 23,w 8],hints 0x75e2784dd76fa138adbe75dbe6fa2b6821389da075da068170681b0775a071a2784dc6685a16f9c671a2b681b8681c6⟩,
⟨32,4,[w 175,w 6,w 7,w 9,w 8],hints 0x6fa139b1be6821389da0681be775a06861b869a1685c76f9a168da3685dd89e138ae1375dbe75dbe775a0775a0689a2⟩,
⟨32,5,[w 6,w 7,w 9,w 154,w 8],hints 0x5b62789e2b84e138ae278ad6d84e1375e6c75d6d84e135b66c9b1d784dd75b6a96f9d78adbe682276816d84e135b62789da084da06822b681dd615b07762b775a0615a0681d7681dd5c1dd775d7775a05c1a0686136861a89e1b86a13869a189da168449685b28adb26c845689a18ada268574685c675dc671848719a175da1719a068da1775a3685a0685c6775c6⟩,
⟨32,4,[w 170,w 49,w 6,w 9,w 8],hints 0x6fa13781be68e276b5a368dc6719a38b2138ae137adbe75dbe6cda3689a36822784da0681de6f9a0719a3681a36c1a0⟩,
⟨32,5,[w 49,w 6,w 7,w 9,w 23,w 8],hints 0x21389e1389dbe84e6c6f9d66f9a084e276804b681a05c1a06f9dd681c689e13719a1685be71971681dd681c689e138ae138ad6d1162b8adbe121be6c1a08adc6111c6⟩,
⟨32,6,[w 49,w 6,w 7,w 9,w 8],hints 0x5b5be9b1be5b66e84e135b66e9b1e15b5be84dbe5b5a089da05b56d84e135b56d89e275b5a084da05c1a0759a05c1dd6f9be5c1dd759dd5c1a06f9a05b5a184da15b61a89e1b5b61a84e1a5b5a189da15d1a16f9a15c5c6759c7131c66f9c65c5a1759a15c1c6681a35c1a1775a35c1a1681a15c1c6775c65b56d89e275b62b84e135b62b89e2b5b56d84e135b62b791e45b56d6f9be5b44a791d75b62b6f9be61585615b06162b681a05b62b6c9b25b56d685a15b4476c9a25b62b685a2⟩,
⟨32,6,[w 100,w 6,w 7,w 9,w 8],hints 0x5b5bd9b1bd5b66d84a125b66d9b1ec5b5bd849bd5b59f89d9f5b62a84a125b62a89e2a5b59f8499f5c19f7599f5c1dd6f5bd5c1dd759dd5c19f6f59f5b5a1849a15b61989e1b5b61984a195b5a189da15d1a16f5a15c5c6759c75d1c66f5c65c5a1759a15c1c667da35c1a1775a35c1a167da15c1c6775c65b56d87e1f5b62b84a125b62b87e135b56d84a1361585615be6162b6f5be5b5706c1b05b62b67d9f5b62b6c1a05b56d67da05b62b6c9b25b56d685a15b5746c9a25b62b685a2⟩,
⟨32,4,[w 112,w 7,w 9,w 23,w 8],hints 0x84e1a8696d6fa139b1be75dbe682138a9a08a9a06821a681be775a071a2b84dc6689a271a2b6f9c671a2b681dd681c6⟩,
⟨32,4,[w 6,w 7,w 9,w 320,w 8],hints 0x84e2b84d856fa139b9be75dbe682138a9a08ada068170681be775a071a1a869c6689a26f9c671a1a681dd681c6⟩,
⟨32,4,[w 173,w 6,w 7,w 9,w 8],hints 0x75e137b1d7682138a9a0681de775a071a1a869c671dc7719d7681dd681c684e2b84e6c6f9be681dd681dd689a2869c6⟩,
⟨32,5,[w 6,w 112,w 7,w 9,w 8],hints 0x6fa6c6fa6d84e139b66c7b1be84dbe6816d6822a84e138a9708a9a084da0681d7681dd6f9be775d7775a06f9a06161384e2b9b22b8ae1384d859b26c8adbe6f85175dd7141be6fa2b75dd75c1a06822b775dd8ada068170775dd5b61384e1a9b21a86a138696d9b26c869be6f97175dd713dbe6fa1a75dd7869a068170775dd5c1a06821a775dd5b6c568a1a8ada2⟩,
⟨32,4,[w 6,w 7,w 153,w 23,w 8],hints 0x84e6e84d6d6fa138adbe75dbe6fa2b682138a9a08a9a06822a681be775a071a2184dc6689a26f9c671a2b681dd681c6⟩,
⟨32,4,[w 213,w 6,w 7,w 9,w 8],hints 0x6fa139b9be682138a9a0681be775a068a1b865a2689c76f9a268da3689dd89e138ae1375dbe9b9be775a0775a0719a2⟩,
⟨32,5,[w 6,w 7,w 9,w 153,w 8],hints 0x6166c87e2b84e138ae6c8ad8584e135b66c9b26e84e139ba6c9b96d84e135b6cb6fa6e8adbe6816d6822a84e138a9708a9a084da06822b681dd5c1dd7762b775a05c1a068170681dd9b9dd77570775a09b9a068a1368a199b21b86613865a29b1a268854689c68adc671850719a28ada268974689c69b9c671853719a29b9a2719a068da2775a3689a0689c6775c6⟩,
⟨32,4,[w 104,w 39,w 6,w 7,w 9],hints 0x681be775a06f9c671a1b681dd681c68adbe9b9be8b1a08ada0891c6869c66f9d76fa136822a68213689a271a1b87e13⟩,
⟨32,5,[w 39,w 6,w 7,w 9,w 23,w 8],hints 0x21315a135b5be84e6c6f9d76f9a084e2a6822a681a08a9a06f9dd681c69b213719a2689be71971681dd681c687e138ad6d1422b8adbe14dbe8a9a08ada08adc613dc6⟩,
⟨32,6,[w 39,w 6,w 7,w 9,w 8],hints 0x5b5be9b1be5b66d84e135b66d9b1ec5b5be84dbe5b5a05b5a05b62a84e135b62a5c22a5b5a084da05c1a075da05c1dd6f9be5c1dd75ddd5c1a06f9a05b5a284da25b6199b21b5b61984e195b5a29b1a25d1a26f9a25c5c675dc715dc66f9c65c5a275da25c1c6681a35c1a2775a35c1a2681a25c1c6775c6615856161f6162b84e135b62b9d22b5b56d6f9be5b4559d26e5b62b6f9be5b5708aa2a5b62b681a05b62b8aa2b5b56d681a05b62b88e235b56d689a25b45288e1a5b62b689a2⟩,
⟨32,4,[w 10,w 58,w 23,w 55,w 8],hints 0x67e1289d9f68627849a167da16861c6a230849a867da867f9a685a86866f87e1284e136c19f681a06c9a1689a26e1b86e5a8⟩,
⟨32,5,[w 10,w 7,w 58,w 9,w 23,w 8],hints 0x68627849a16f6129adbd759a17166b849c5685c56870b6f5c57157467e1289d9f6859f6861c67dbd1659f7719f87e1284e136c9a1689a272dbd6f9be73dc5719c66c19f681a0⟩,
⟨32,5,[w 10,w 6,w 58,w 9,w 55,w 8],hints 0x67e1289d9f75a12785d66f59f7726b849dc67ddc67f0d759dc7726f68627849a167da16861c685bf165a1715a187e1284e136c19f681a0791d675dd77a9dc775dd6c9a1689a2⟩,
⟨32,5,[w 10,w 6,w 58,w 9,w 8,w 51],hints 0x8499f6f59f7599f6f627785bd67ddc67f0e89e2a8a96d6f66d6f62a67da16857168614871a1685d66f5a1715a16c19f681a089e2b8ad7072dbd6f9be8aa2b8ad6d6c9a1689a2⟩,
⟨32,4,[w 218,w 10,w 6,w 7,w 9],hints 0x67dbd7719f685c5715a167da1685c572dbd6f9be6c19f681a06c9a1689a26f5e16f61267e2a67e126861b6861b84e1387e12⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 188,w 8],hints 0x8485d8496d6f612785bd9b5bd67e1289d9f8a99f67dbd7719f68627849a1865a1685c5715a167da1685c587e1284e136162b8ad6d72dbd6f9be6c19f681a06c9a1689a2⟩,
⟨32,5,[w 322,w 10,w 6,w 7,w 9,w 8],hints 0x9c2129b61267e1289d9f67dde7719f68627849a1685c7715a167da1685c587e1284e138ae6d9ba2b6c19f681a06c9a1689a284a6b84a6b6f5bd67ddc67ddc685c5685c58ad858ad6d⟩
]
def nb3 : Array Node := #[
⟨32,4,[w 189,w 10,w 6,w 7,w 8],hints 0x67e128a99f68619865a167da1685c787e1284e136c19f681a06c9a1689a26f5e1849bd67dde67dbd685c7685c76f9be72dbd⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 8,w 201],hints 0x9ae12181bd6f5746f612785bd7719f67e128a99f67dbd7599f715a168619865a1685d66f5a167da1686196162b8ad6d87e1284e1372dbd6f9be6c19f681a06c9a1689a2⟩,
⟨32,5,[w 191,w 10,w 6,w 7,w 9,w 8],hints 0x6f6709b5bd67e2a8a99f67dbd7599f6861b865a1685d66f5a167da1686199ca2b8ae6c72dbd6f9be6c19f681a06c9a1689a284a126f66d6f66d67ddc67e2a685c5686195b62b6162b⟩,
⟨32,6,[w 10,w 6,w 7,w 58,w 9,w 8],hints 0x1bd9adbd9b61284a6d9ade16f6126f56d84a1218a6b9ac6184a125b66b9ad746f5bd17e6d9b45e6f5bd5d26d9b59f89d9f5c2128485c89e2767e1267d9f7599f5c1bd6f45b759d667dbd67d71a95dc67d8567da1849a18ca2789e3284a1268627685a16f5a15c5d67585a6f5bd685d668570b05c5685856857067d9f68571685705c21ca3a1f87e2b84a128ae1f84d7084a138adcb72d706f5bda39cb6fa2b6f5bea39856162ba3a2b8ad858ad70a396da39b06c22b67d9f8adb06817067da08adb26c970685a1a39b268a2b685a2⟩,
⟨32,5,[w 174,w 6,w 7,w 9,w 23,w 8],hints 0x21389e1389dbe84e6c6f9d66f9a084e2a6822a681a08a9a06f9dd681c689e13719a1685be71971681dd681c689e138ae136162b5c5be8a9a08ada05d1c6⟩,
⟨32,4,[w 10,w 7,w 23,w 50,w 48],hints 0x6f5c57179b6f5d66f5ae685a1715e167dbd7719f7719f67dc57bd9f67dca72dbd6f9be73dc5719c6749d274dca6c19f681a0⟩,
⟨32,5,[w 10,w 7,w 9,w 23,w 8,w 50],hints 0x89dc5685a17170c84a19865ae715bd715746f612195bd759bd7719f67dc567e128a99f8a99f67e1967dbd7719f73dc5719c687e1284e1388e1986a1a72dbd6f9be6c19f681a0⟩,
⟨32,5,[w 10,w 6,w 7,w 23,w 55,w 8],hints 0x6f61289dbd75a27849d66f5d66f7137721289ddc67d9f759dc7726f71627849c56f5c571571685a16a1a8165c587e1284e1372dbd6f9be791d675dd77a9dc775dd73dc5719c6⟩,
⟨32,5,[w 170,w 10,w 6,w 7,w 9,w 8],hints 0x6f612785bd89e128aa12779bd759bd68627849a1685c5715a168da3685c587e1284e1372dbd6f9be8aa2b8ac4b6c9a1689a284a2784a276f5d66f5d667d9f715a1715a15b62b6162b⟩,
⟨32,5,[w 10,w 6,w 7,w 23,w 8,w 48],hints 0x849bd6f5d66f7159ae6d785e167dbd7719f67e2a8a99f8a99f67e2a6f5c57157171615195c5685a167ddc67dc572dbd6f9be9ca2b8ae6c8ae6d9ba2b6c19f681a073dc5719c6⟩,
⟨32,4,[w 236,w 10,w 6,w 9,w 8],hints 0x6f612785bd68e19865a368dc5715a387e1284e1372dbd6f9be6cda3689a367e2a8499f67dde6f59f715a367da3681a06c19f⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 8,w 199],hints 0x89e12759bd6f612785bd1a99f67d7067e128a99f67dbd7719f685a171619865c56f5c57161967ddc67dc56162b8ad6d87e1284e1372dbd6f9be6c19f681a073dc5719c6⟩,
⟨32,5,[w 104,w 10,w 6,w 7,w 9,w 8],hints 0x6f6279b5bd67e2a8a99f67dbd7719f7161b865c56f5c57161967ddc67dc589e2b8ac5672dbd6f9be6c19f681a073dc5719c684a126f5d66f66d67e2a67e2a685a1716195b62b6162b⟩,
⟨32,6,[w 10,w 6,w 7,w 9,w 23,w 8],hints 0x16d84a121b22789c6b84a125b62789dbd9adbd5d212848699ae6b6f6126f571aa1d66f5856f59f89d9f8aa1284a2a89e2a67e1267e2a1a22a67d7067d9f1799f8a9708a99f5d19f771bd6f5dc19ddc67dbd67dc5849c55c62789c6684a127162771574b0da171585685746f5bd71571715715c5717159f67d71771dc1699f67dc5771c5a421f87e2b84a128ae1f84c5784a138ad858ac64a416da41856162ba422b8adcb72d746f5bda41cb6fa2b6f5bea41b06c22b67d9f8adb06804c67da08adcf73d71715c5a41cf71a2b715c6⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 50,w 51],hints 0x84a2784b1c6f5d6759bd759bd6f5d667d9f89e2a8a970759bd759bd84a1986571685a16f5d66f5d66b5ad8721987e1284e1389e2b8ad6d72dbd6f9be8aa2b8ad6d88e1986a1a⟩,
⟨32,5,[w 228,w 10,w 6,w 7,w 9,w 8],hints 0x6f612785bd7721289ddc779bd771bd68619865a1685d66f5a168da3685dc87e1284e1372dbd6f9be7a9dc775dd6c9a1689a284a2784a276f5d66f5d667d9f715a1865a15b62b6162b⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 50,w 48],hints 0x84a2784b1d6f5bd9ae6d785e167ddc7719f7719f67ddc67ddc7719f84a19865ae685a1729ca1961967ddc67ddc87e1284e139ca2b8ae6c8ae6d9ba2b6c19f681a088e1986a1a⟩,
⟨32,5,[w 194,w 10,w 6,w 7,w 9,w 8],hints 0x75a129add667e128a99f67dde7719f71619865c571dc7715d667ddc67dc587e1284e13791d675dd76c19f681a073dc5719c684a2784a6b6f5bd67ddc67ddc685a1865c58ad858ad6d⟩,
⟨32,6,[w 10,w 6,w 7,w 9,w 8,w 50],hints 0x171aae2784985849d61c5d66f5746f5bd1adbd75974759bd5b5bd9b61284a6d1c26d6f6126f5dc1bddc67d7067d9f1859f771707719f5b59f8aa1284a2a1ba2a67e1267d9f7599f771bd6f5dc759dc67dbd67d6db15a1865856856d84a12865718656d5b5ae865bd6f571759d6199bd6f619759d68659f67e32771dc8c99f67e19771dca49856162ba4a2b8ad858ad6da496da4a1f87e2b84a128ae1f84d6d84a138adcb72d6d6f5bda49cb6fa2b6f5bea49b06c22b67d9f8adb06816d67da08ae2388d6d86619a4a2386a2b8661a⟩,
⟨32,5,[w 216,w 10,w 6,w 7,w 9,w 8],hints 0x6f612785bd67e1289d9f67dbd7719f86e1b8662771dc76f5d668da367ddc87e1284e1372dbd6f9be6c19f681a088e1986a1a89e1289e12759bd759bd7719f7719f685a18ad858ad6d⟩,
⟨32,5,[w 10,w 6,w 9,w 55,w 8,w 51],hints 0x849dc67d9f7730f89e2a8a96d771d67717475a27785d66f5bd715a1685c568619865a1865a168619685c5715a17a9dc775dd89e2b8ad708aa2b8ad6d791d675dd76c9a1689a2⟩,
⟨32,4,[w 161,w 10,w 7,w 9,w 8],hints 0x71e1b785c768e1b8a9a368dc7771a38921b84e1b741c76f9c76cda3681a36861b865a1685c7715a1715a3685a3689a26c9a1⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 8,w 46],hints 0x84a126f5bd75a27785d667d9f7722a8a9dc759dc7722a1d5a16857168619865a1685c5715a1715a1685c56162b8ad6d89e2b8ae6c791d675dd77a9dc775dd6c9a1689a2⟩,
⟨32,5,[w 334,w 10,w 6,w 7,w 9,w 8],hints 0x75a129b5d6772128a9dc759dc7722a6861b865a1685c5715a1715a1685c587e1284e13791d675dd77a9dc775dd6c9a1689a289e126f5bd75a6d67d9f7722a68619686195b62b6162b⟩,
⟨32,6,[w 10,w 6,w 7,w 9,w 55,w 8],hints 0x16d89e271de128487689e275b612849d69add69de1284a779ade175a1275970aa5bd759856f5dc89ddc5c2128487489e277721277174b119f7718567d74759d677170771705c26f686126861989e1b86612865a189da186473865a15c5a16845e686195c61968574685c5759c571467715a1759a171570715a1771a16845b685c5771c5a461f87e2b84a128ae1f84d7084a13a45856162ba462b8ad858ad70a456d8ade479170759d6a45e475e2b759d7a45ea7aa2b771dc8adea77570771dd8adb26c970685a1a45b268a2b685a2⟩,
⟨32,5,[w 200,w 10,w 6,w 7,w 9,w 8],hints 0x6f612785bd67e128a99f67dbd7599f7161b849c571dc7715d668da367dc587e1284e1372dbd6f9be6c19f681a073dc5719c689e1289e12759bd759bd7719f8a99f685a18ad858ad6d⟩,
⟨32,5,[w 10,w 6,w 7,w 9,w 51,w 48],hints 0x84a1289f1f6f5bd9ade17857489e2a8a97067d9f781e07862a685c5715a1715a1685c5685c5715a1715a1685c589e2b8ad6d9ca2b8ae6c7b1ec9b9e18aa2b8ad6d6c9a1689a2⟩,
⟨32,5,[w 301,w 10,w 6,w 7,w 9,w 8],hints 0x6f6279adbd7722a8a9dc779bd771bd68619865a1685c7715a1715a1685c589e2b8ae6c72dbd6f9be7a9dc775dd6c9a1689a284a1289e6b759bd67d9f8a9dc685c5685c58ad858ad6d⟩,
⟨32,6,[w 10,w 6,w 7,w 9,w 8,w 51],hints 0x170abe1289d85849bd1edbd75974759d61d9d66f5746f5bd5b5bd9b62789e6d1e9e16f6276f56db1d9f8a98567d6d89e278a9708a96d5b56d8a9d6759706f5bd1d1d675a2a6f5bd71479715a15c5a168461685c55c5c56856d6861989e198646e865a189da1685bd685c5759c7715bd715a1759a171570715a18a9a16845c685c58a9c5a55856162ba562b8ad858ad6da556da562789e2ba562b8ae278ad6da55708adcb72d6d6f5bda55cb6fa2b6f5bea562a8aa2ba562b8ae2a8ad6da556d8adb26c96d685a1a55b268a2b685a2⟩,
⟨32,5,[w 217,w 10,w 6,w 7,w 9,w 8],hints 0x6f612785bd67e128a99f67dbd7719f6861b849a1685c76f5a168da3685dc87e1284e1372dbd6f9be6c19f681a06c9a1689a289e129ae12759bd9b5bd7719f7719f715a18ad858ad6d⟩,
⟨32,5,[w 187,w 10,w 6,w 7,w 9,w 8],hints 0x75a27785d667e2589d9f67dde7599f68619865a1685c5715a168da3685c589e2b8ae6c791d675dd76c19f681a06c9a1689a284a129ae276f5bd9b5d67719f715a1715a15b62b6162b⟩,
⟨32,6,[w 10,w 6,w 7,w 9,w 8,w 48],hints 0x174ad2129ad858496db2dbd9b5856f56d9ae6b9b5749b56d5b5e167c7e67ddc5c1dc770767719f5c19f67d6d67e2a9ae2a8a87a8a99f9ad9f67e7767ddc9b5dc772777719f9b59f6847d685c55c5c57146b715a15c5a16856d686199ae1986470865a19ada168574685c59b5c571469715a19b5a17159f68da1771a36859f685c5771c5a65856162ba662b8ad858ad6da656da66729ca2b9ae2b8ae728ad6d9ae6c8ae748ad6d9b66da66749ba2b9b62ba65b06c22b67d9f8adb06816d67da08adb26c96d685a1a65b268a2b685a2⟩
]
def nb4 : Array Node := #[
⟨32,7,[w 10,w 6,w 7,w 9,w 8],hints 0x5b5bd9adbd5d26d84a121fe6d9ade15b5bd849bd5b59f89d9f5c22a84a121f22a89e2a5b59f8499f5d19f7599f5c1dc6f5bd1e1dc759dc5c19f6f59f5b5a1849a15c61989e1b1ca1984a195b5a189da15d1a16f5a15c5c5759c71b5c56f5c55c5a1759a15c1c567da35c5a1771a318da167da15c1c5771c56158587e1f6162b84a126162b87e136145884a136162b72dcb6144e6f5bd6158572dbe6162b6f5be615856c1b06162b67d9f6162b6c1a06144d67da06162b6c9b261443685a1615856c9a26162b685a2⟩,
⟨33,4,[w 15,w 25,w 6,w 197,w 33],hints 0x6f609831bd672096b19c671c769d9c67e0d8359f67dbd9499f68da367dc38260f83e4d72dbd6f9be6bd9c6759d6c19f681a0⟩,
⟨33,5,[w 15,w 25,w 171,w 6,w 31,w 33],hints 0x1bd8260c6f59c825ac671c769d9c84a095bdbd205bd8599c67e0d8359f67dbd9499f68da367dc367d6e60d9f8260f83e4d72dbd6f9be6bd9c6759d83d6e5be0f6c19f681a0⟩,
⟨33,4,[w 186,w 15,w 25,w 6,w 33],hints 0x71e166b1c767e0d8359f7b59f67dc787e0f83e13741c7709c76c19f681a06f60c849bd6719c6f5c767e5267dbd6f9be72dbd⟩,
⟨33,5,[w 15,w 25,w 6,w 31,w 33,w 351],hints 0x209824836f5bd5bdbd84a506f59c67212859ac6f6506f6166119f67d6e67e0d8359f67dbd9499f8359f67e0d5be0f83d6e87e0f83e1372dbd6f9be83e1685e0f6c19f681a0⟩,
⟨33,5,[w 342,w 15,w 25,w 6,w 31,w 33],hints 0x1bd8260c6f61b85a096f6506f61667e0d8359f67dbd9499f8359f67e0d8260f83e4d72dbd6f9be83e1685e0f6c19f681a084a096f6506f6506719c67e0d67e0d5ba0f5be0f⟩,
⟨33,5,[w 178,w 15,w 25,w 6,w 31,w 33],hints 0x1bd84a506f61b8499c671c769d9c67e0d8359f67dbd9499f68da367dc387e0f83e1372dbd6f9be6bd9c6759d6c19f681a082609941bd941bd8599c8359f8359f83d6f83d6e⟩,
⟨33,6,[w 15,w 25,w 6,w 31,w 33],hints 0x5bdbd931bd5be50826095be509320c5bdbd825bd2199c8499c216168260921216849ac2099c8259c5bd9c6f59c5bdc1941c75bdc16f5a75bd9c9419c5b99f8259f5ba0d84a0d5ba0d8260d5b99f8499f5b99f99d9f5b96e6f5bd5b96f99e525b99f6f59f5ba0d671a35b99f705a35b99f6719f5ba0d705c35b96f826095ba0f84a0f5ba0f8260f5b96e84a135ba0f72dcb5b96e6f5bd5b96f72dbe5ba0f6f5be5ba0f6bdaf5b96e6719c5b96f6bd9d5ba0f6719d5b96e6c1b05ba0f67d9f5ba0f6c1a05b96e67da0⟩,
⟨34,6,[w 94,w 156,w 143,w 103,w 136],hints 0x5b5bd8ddbd5b63c84a125b63c8dde15b5bd849bd5b59c8499c5b6168de165b616849ac5b59c8dd9c5b59c6f59c5b5c18f1c15b5c16f5a75b59c8f19c5b59f96d9f5b56d84a125b56d96e3a5b59f8499f5b99f7599f5b9dc6f5bd5b9dc759dc5b99f6f59f5b56d6719c5b59f7059f5b59f6719f5b56d705c35b5a1849a15b6198de195b61984a195b5a18dda15b9a16f5a15b9c5759c55b9c56f5c55b9a1759a15b56d6719c5b5a1761a15b5a1671a15b56d761da5b9c567d9f5b9a1771a15b9a167da15b9c5771c5⟩,
⟨35,6,[w 255,w 1,w 4,w 0,w 3,w 16,w 2],hints 0x1f680e0384dd77d9fd75dd675d9c7d9fb6719c6bdaf6719c709b6671a084df6681a0775dd681a0775dd6819c681a0711a17da09685a180da2685d75b9a1671a1685d9681a1685dd825f6825f683e03c15d75b5d76bd9c6bd9cc11a05bda06c9a1⟩,
⟨35,6,[w 245,w 1,w 4,w 0,w 3,w 16,w 2],hints 0x1f680e0384dd77d9fd75dd675d9c7d9fb6719c6bdaf6719c709b6671a084df6681a0775dd681a0775dd6819c681a0711b27d9f86c9b16ca036c9c6719b2671b2671db681b2681c684df684df683e035b9d7671af671af681dd681dd685a1⟩,
⟨35,5,[w 1,w 4,w 0,w 42,w 16,w 2],hints 0x6fa0380dbe75df67f5d76f9d76fa03671f67ed9c671af6759d75d9c67217682387d9a0681b0775a075da06816e671a0681c4719f6869c66f9c671a03685a1719d7671b5671db681b8681c6⟩,
⟨35,5,[w 1,w 4,w 0,w 3,w 244,w 2],hints 0x7da0380e136f9f67f5be759be675f67ed9d85d9d67603675c26d99d682077d9a080da06818b681be775a0675a0681c4689f67e1a2685a268a03689c6719a2675a2689db681a2689c6⟩,
⟨35,5,[w 1,w 4,w 0,w 3,w 243,w 2],hints 0x7da0380e136f9f67f5be6f9d775dbe675f67ed9d675d97659d675c26d99d682137d9a0681dd775a0681be775a0675a0681c4685f6869a168603689a2685bc6f9a1675a1685d9681a1685dd⟩,
⟨35,6,[w 40,w 1,w 4,w 0,w 3,w 16,w 2],hints 0x1f680e035b5d77d9fd75dbe6f99c7d9fb6719c6bd9d6759c709b6671a08e1f6681a06c1dd681a0775dd6819c681a071208869f683e0381603869d75b9d7671d9671d9681dd681dd825f623603232035bdd722dd7671d9671d9681dd681dd685a1⟩,
⟨35,5,[w 1,w 0,w 81,w 16,w 2,w 14],hints 0x7f1a06c1a080da06fa0380dbe775a075df67f5d7759be6819c681c2671f66a99c671af6759d671d96d99c681a1685c6685f67e1a1685b2689a2685d75b9a1671a1685db⟩,
⟨35,5,[w 18,w 1,w 0,w 16,w 2,w 14],hints 0x8e1dd6f9d5775be6fa0380dbe7099c671c4671f66a99c671af6759d719a1685c6685f67e1a1685b2689a2671a1685db681a075dfd7d9d780dbe75dbe671b6671c2685c6685c6⟩,
⟨35,5,[w 90,w 1,w 0,w 3,w 16,w 14],hints 0x775a0775a0775a0775a0901d76819c681c4671af6bd9c671c26d99c681a1685c6685b26c9a1685c6719a1671a1685db775a0775a0e660375dfd75df66bd9c6bd9c6c9a16c9a1⟩,
⟨35,6,[w 1,w 0,w 3,w 16,w 2,w 14],hints 0x5bb0284df6681a05d5dd6c203681a080ddd77575681a05b5f67da032460380df680d6d5b56d241dd775d7681a075ddd7748f681a075e3b75d6d7d9f65b63b7f5d77d9d75b7116f9d780dbe709a06819ce7d9c671a0681c2e7dc467227672187d9f6862276a99c7d99c6722b671af80daf6be2b6759c80d9d671d7671c2e7dc2709d76d99ce7d9c719a0681a1775a1685a0685c6775c6686096861a7d9f686a097e1a17d9a16860f685b280db26ca0f689a180da26856e685c675dc67196e719a175da1e7d9c671a1765a16859c6879f765db⟩,
⟨35,5,[w 18,w 1,w 4,w 0,w 16,w 2],hints 0x6fa0380dbe671f67ed9c671af6759d776387d9dd755be775be671c2671c4685f67e1a1685b2689a2671a1685db719a1685c675dfd7d9d780dbe75dbe671b6671c2681a075ddd685c6685c6⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 16,w 2,w 14],hints 0x2137db7d80e03c9df680e035b49375dd75bdd77d9fd75dbe6f9c26719c7099c7d9fb6719c6bd9d6759c709b6671a0681f65ba3b80e0180e9d75d6e75d6e671c2671c2719a1685c6685f67e1a1685b2689a2685c6719a1671a1685db719a1685c6⟩,
⟨35,6,[w 37,w 1,w 0,w 3,w 16,w 2],hints 0x5b6388120384e0480e3880d6d84e1375e3875d6d84e135b6387f1d784dd75b7596f9d780dbe67213672188e218862138619c8e19c6722b671af80daf6be2b6759c80d9d671d7671c2e85c2709d76d99ce859c686136861a8e21a86a13869a18e1a16860f685b280db26ca0f689a180da26856e685c675dc67196e719a175da1e859c671a1765a16859c687a1765dbc416e7d9a084da06816e681dd80db077702775a080da0681d7681dd5b9dd775d7775a05b9a0e859c671a0709a06819c683a1709c4775a1685a0719a0681a1685dd719c6⟩,
⟨35,5,[w 90,w 1,w 4,w 0,w 16,w 11],hints 0x75e0375e13671c26d99c671af6bd9c681dd775a0681dd775a0671a0681c4685c6719a1685b26c9a1671a1685db681a1685c675dfd75df67b2036bd9c6bd9c775a0775a06c9a16c9a1⟩,
⟨35,6,[w 1,w 4,w 0,w 16,w 2,w 11],hints 0x5bf037d9fd75dd75b5d76fa03c5dbe80dd775d6d5b7395b5fd7f60325a0380dfd80d6d5b5ec671d7671c2e81c2709d76d99ce819c6726c672177f5fd85e6c85d9c7f59c6722b671af80daf6be2b6759c80d9d681d7681dd5b9dd775d7775a05b9a0681fd6816d8e1fc5b5fd7f5a08e1a068203681dd8f5b077603775a08f5a0e819c671a0709a06819c683a0709c46856e685c675dc67196e719a175da16860c6861a7f5fd86a0c7fda17f5a16860f685b280db26ca0f689a180da2e819c671a1765a16859c687a0765db719a0681a1775a1685a0685c6775c6⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 16,w 2,w 11],hints 0x1f67db7d80e03ce63880e035b5d775e385bdfd8f603671c27099c6721785d9c671af6759d671c27099c681dd775a0682388eda0681b0775a0681dd775a0671a0681c4685c6719a16861a869a1685b2689a2685c6719a1671a1685db681a1685c6⟩,
⟨35,6,[w 28,w 1,w 4,w 0,w 16,w 2],hints 0x5b5f67da0384e0380df680d6d84e1367213672177d9f685e137ed9c7d99c6722b671af80daf6be2b6759c80d9d681f66816d84e135b5f67d9a084da068203681dd8f5b077603775a08f5a0e899c671a0709a06819c683a2709c4686096861a7d9f686a097e1a17d9a16860f685b280db26ca0f689a180da2e899c671a1765a16859c687a2765db719a0681a1775a1685a0685c6775c6c856f7f5d77d9d75b56d6f9d780dbee89c2709d76719c75dc26dba26719c5b9dd775d7681a075ddd7756e681a075dc67196e685a15b9c6719d7685a1⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 16,w 2,w 242],hints 0x2137db7d80df680d6d5b5d775df67f5d78f5d7671af6bd9c671f67ed9c671af6bd9c671c26d99c681dd775a0682387d9a0681dd775a0681dd775a0671a0681c4685b26c9a1685f67e1a1685b26c9a1685c6719a1671a1685db681a1685c6⟩,
⟨35,6,[w 90,w 1,w 4,w 0,w 3,w 16,w 2],hints 0x1f580e1375e13259d78f5d7672176b19c671af6bd9c671c26d99c68213245a0681dd775a0681dd775a0671a0681c46861a869a1685b26c9a1685c6719a1671a1685db681a1685c67d9f6bf20375f1775f036bd9c6bd9c775a0775a06c9a16c9a1⟩,
⟨35,7,[w 1,w 4,w 0,w 3,w 16,w 2],hints 0x5b56d7d9f626e0384e0326a037da035b56d84e135b5d78e1d75bc997d9f6260978e1fd5b5d77d9d75b56dac1bea59d780dbea459c84d9ccd6177d9f6a461784dfbcd59c7d99ca459c8ad9ccd5af80dafa45af8ad9dcd59c80d9da459c75d9ccd5c2cd5c2a45c275db6cd59ccd59c5b5a07d9a05b89584e13250927d9f65b5a084da05bda080da0a59dd62db0a59dd80ddda59a062da05bda075da05b9dd5b9dda59dd75ddd5b9a05b9a0cd7356719ca45a0709a0a45a0671a0cd735709c45b5a1825a123a1a7d9f65ba1a825f85b5a17d9a15b9a183da1229b280db25b9b283da2225a180da25b9a15b9a15bdc675dc65b9c65b9c65bda175da1cd7356719ca45a1765a1a45a1671a1cd735765db5b9c6681a05b9a1775a15b9a1681a15b9c6775c6⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 253,w 2],hints 0xbfe3884e037da0380e3880f7f7d9f65b6388e23d7d9f68f6387b16d7d9f65b77d6fa3d80dbe67627676177d9f685e277ed9d7d99d6762b675c280dc270a2b7099d80d9d6766e675c28f5c270a6e7099d8f59d681f66816d8e2045b5f67d9a08e1a068203681ddac1dd77603775a09fda06825e681dd8f5dd7765e775a08f5a05b59d675a0709a06819d6816d709c468a0968a1a7d9f686a097e1a27d9a268a0f689c680dc671a0f719a280da268a51689c68f5c671a51719a28f5a25b59d675a2765a26899d6896d765db719a0681a2775a2689a0689c6775c6⟩,
⟨35,5,[w 1,w 241,w 4,w 0,w 3,w 2],hints 0x75df67f5d7675f67ed9d675c27099d682047d9a0681dd775a0675a0681c484e0380df66f9be8f5d77099d7099dd75a080da0689f67e1a2689d78fda2675a2689d9681a2689dd689c683da2⟩,
⟨35,5,[w 34,w 1,w 32,w 0,w 3,w 2],hints 0x75df67f5d7675f67ed9d675c46d19d682047d9a0681be775a0675a068218689f67e1a2689c08fda2675a2689db681a2689dd84e0380dd78f5d780d9d85d9d619a080da080da283da2⟩
]
def nb5 : Array Node := #[
⟨35,6,[w 34,w 31,w 1,w 4,w 0,w 3,w 2],hints 0x1d77d9fd75d9d7d9fb6759d709c2675a0811f6681a0775dd6819d681a0711a27d9f8689a275e3f675a2689d9681a2689dd9a5f69a5f66f9be7099d7099d5b9a027da0719a284e0380dd78f5d780d9d85d9d9f5a080da080da283da280d6d27a03⟩,
⟨35,6,[w 76,w 34,w 1,w 4,w 0,w 3,w 2],hints 0x1d77d9fd75d9d7d9fb6759d709c2675a0811f6681a0775dd6819d681a0711c67da09719bc719d7675c6675db681dd681c684e0380dd78f5d780d9d85d9dab1a080da080dc683dc6825f6825f66f9be675c2675c2681dd681dd689a283e0383e03⟩,
⟨35,5,[w 26,w 34,w 1,w 4,w 0,w 3],hints 0x675c26d99d75ddd77604675c2675c4689c6719a2675a2689db719a2689c680dd78f5d780d9d85d9d84ddd80ddd80da283da26f9be75df6675fb675f6681a077604689f8689f68e203⟩,
⟨35,6,[w 34,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x1f6289f65b5d77d9fd75dbe6f99d7d9fb676176759d85d9d709b6675dd97df6775a0681d777640675c2675c4689f67e1a2869a268a1a689c6719a2675a2689db719a2689c684e03caa0380f0080dd7979d780d9d85d9da59dd80ddd80da283da2⟩,
⟨35,5,[w 34,w 1,w 4,w 0,w 3,w 47],hints 0x6f9be7f5d7675c27099d675c26d99d68204775a0681d575da0675a0681c2689c6719a2689c6719a2675a2689db681a2689c684e0380dd78f5d780d9d85d9d8e1a080da080da283da2⟩,
⟨35,6,[w 54,w 34,w 1,w 4,w 0,w 3,w 2],hints 0x1d77d9fd75d9d7d9fb6759d709b6675a0811f6681d575da0675a0681c2689f67e1a2689c6719a2675a2689db681a2689c684e0380dd7979d780d9d85d9db21a080da080da283da25b5f6291f66f9be7099d7099d775a0719a2719a2df603e1603⟩,
⟨35,7,[w 34,w 1,w 4,w 0,w 3,w 2],hints 0x5b5be981be5b63d7d9f65b63d981fd5b5be7d9beb1d9d89d9ddea177d9f6b1e1789dfbde99d7d99db1d9d6f99dde9c28f5c2b1dc26f9b6de99d8f59db3da07d9a05b56d5ba045b56d7d9f65b5a05b5a0295a075da05b9dd6f9be28ddd75ddd5b9a06f9a0deb7a6759db1da0709a0b1da0675a0deb7a709c45b5a2825a25b61a7d9f65b61a825f85b5a27d9a25b9a26f9a2285c675dc65b9c66f9c6281a275da2deb7a6759db1da2765a2b1da2675a2deb7a765db5b9c6681a05b9a2775a25b9a2681a25b9c6775c663a8763a13b3e037da035b6038f6035b56d6f9be5b49d8f63d5b6036f9bedea0385e03b1e2b6759db1e2b85e17dea036759db3d8bb3d8bb3e03681a05b6035b603b3d8b681a05b60386a035b60f689a25b60f86a0f5b603689a2⟩,
⟨35,6,[w 1,w 215,w 4,w 0,w 3,w 2],hints 0x75a3875a3d7d9f68f6387f5d67d9d667213672177d9f685e137ed9c7d99c671d6671c28f5c2709d66d99c8f59c681f66816e84e135cdf67d9a084da0681d6681dd8f5dd775d6775a08f5a05c59c671a0709a06819c6816e709c45b5f67da0384e0380df680d6d84e1380de46fab0759bea59e475e03759d780daf6be2b6719c8adaf676036719d62f0d6c203681a080f2480d8b681a0686096861a7d9f686a097e1a17d9a16856e6856f759d65b96e8fda1759a15b99c671a1761a16859c68571761d8869a0681a1775a1685a06861a775dd6860f685b280db26ca0f689a180da2⟩,
⟨35,5,[w 64,w 12,w 1,w 0,w 3,w 2],hints 0x75a13901d6672188619c671c36919c6861a869a1685bf905a1671a1685da8120480e13791d675dd76bd9c6759d6c9a1689a27d9a0681be775a0671a068218685a0685dd681b0619a0⟩,
⟨35,6,[w 12,w 1,w 32,w 0,w 3,w 2],hints 0x75a3875a3d7d9f68f6387f5d67d9d667213672177d9f685e137ed9c7d99c671d6671c38f5c370dd66919c8f59c681f6680a884e13621f67d9a084da0681d6681dd8f5be775d6775a08f5a0e719c671a085da06819c6839c85e18686096861a7d9f686a097e1a17d9a1686526856f759bf5ba528fda1759a1e719c671a1761a16859c6879c761da869a0681a1775a1685a06861a775dd27df67da0384e0380df680f2584e1380de479325759d65bde475e03759d780daf6be2b6719c8adaf676036719d622f96c203681a080db26ca0f685a183db268a03685a2⟩,
⟨35,5,[w 350,w 1,w 4,w 0,w 3,w 2],hints 0x75df67f5d7675f67ed9d675c26dd9d682047d9a0681dd775a0675a0681c3689f67e1a2689d78fda2675a2689db681a2689dd84e0380df66f9be8f5d77099d7099d62da080da0719a283da2⟩,
⟨35,6,[w 12,w 1,w 4,w 0,w 3,w 2,w 59],hints 0x7d9f66f9be8f5d675a3d831d6671c27099c6721785d9c671c27099c6816e621a06824d939a0681dd775a0671a0681c3685c6869a16861a869a1685d68fda1671a1685d8681a1685dd2aa0380d8e9a60380e4d791d675dd76bd9c6759d6c1a06c9a1689a2⟩,
⟨35,7,[w 12,w 31,w 1,w 4,w 0,w 3,w 2],hints 0x1d68e1d68f5f67da3d8e1fd759f67599c84d9c85df67da1784dfb671f66719c7599c70a3d709c2759c26723d671a07d9a05ba1384d737d9f668213681a0759a07763d775dd759dd6823d682e06719c681c2681a0671a0b81c270da1825a1869f67da1a825f8685f6685a15b9a15bdd67596e5ba3fb819c671a1761a16859c686e0761d8869a0681a1775a1685a06861a775dd5b64d935867d9f62ae4d9356d7d9f6b196e6f98b759beb5dc270a7a6719c9e9c270ae06719c5b96e5b988681a06216f2a56e681a0ab16f7198b685a1281f67da0384e0380df680e7e84e1380de47927e759d65bde475e03759d780daf6be2b6719c8adaf676036719d9f67d6c203681a080db26ca0f685a183db268a03685a280e7e80e7e6398e5be7e29e0363a03⟩,
⟨35,7,[w 76,w 12,w 1,w 4,w 0,w 3,w 2],hints 0x1d68e1d68f5f67da3d8e1fd759f67599c84d9c85df67da1784dfb671f66719c7599c70a3d709c2759c26723d671a07d9a05ba1384d737d9f668213681a0759a07763d775dd759dd6823d682db6719c681c2681a0671a0b6dc270dc6825c65c5f67d96e82609719f67196e5b9bc7196e7196f759d6b6d9c671c6761c67199c672db761da719a06816e775dd5b9a0681c6775c6285f67da0384e0380df680eae84e1380de4792ae759d65bde475e03759d780daf6be2b6719c8adaf676036719dab2ac6c203681a080eae80e0f719c683eae83e03719c65b609825867d9f65be098256d7d9f6a4d6e6f98b759bed5d9c6727a709c29e99c672db709c25b9a068188775dd621a06816e775dd9f56f6858b719a163a0f83eae80e03aba0f83d8e80e03⟩,
⟨35,6,[w 263,w 1,w 4,w 0,w 3,w 2],hints 0x6fa386fa3d7d9f68f6387f5be7d9be67627676177d9f685e277ed9d7d99d675be675c28f5c2709be6d99d8f59d681f66816d8e2075b5f67d9a08e1a0681d6681dd6f9be775d6775a06f9a05b59d675a0709a06819d6816d709c468a0968a1a7d9f686a097e1a27d9a2689be68971759d65b9be6f9a2759a25b59d675a2761a26899d6896d761d8869a0681a2775a2689a068a1a775ddb3df67da038e20380df680e878e21380dbe6f972759d6231be6fa03759d780d9d6762b761d88ad9d67603761d962da068203775dd80da06818b775dd80da268a0f869a183da268a0386a03⟩,
⟨35,6,[w 12,w 1,w 4,w 0,w 3,w 42,w 2],hints 0x8e1f6825f66f9f68e1be759be671f67ed9c85d9c67217671c269d9c682387d9a0621a06816e681be775a0671a0681c3719f6869c6685a171a1a6f9c671a1a671c6671da681dd681c67da0380e3880d8e2320380dbe22dbe6bd9c6759d6c1a080dc6815c6⟩,
⟨35,7,[w 40,w 12,w 1,w 4,w 0,w 3,w 2],hints 0x1be8e1be8f5f67da3d8e1fd6f9f66f99c89d9c85df67da1789dfb671f66719c6f99c70a3d709c26f9a76723d671a07d9a05b6388e16d7d9f668238681a0759a0775be6f9dd759dd681be682dc6719c681c2681a0671a0b71c270d8661a0886986869867d9f6869be6f971759d65b9be6fa1a759d6b719c6721a761d88699c672dc761d8869a068232775dd8c9a06821a775dd5b5f67da038e20380df680eb78e23880de4792b76f9be239e475e036f9be80daf6be2b6719c8adaf676036719dadab66c203681a080eb780e0f86a0f83eb78160386a03a71868258b7d9f65bdbe6f986759d62bdbe6f986759d6d799c6727a761d89e99c672dc761d85b9a068186775dd621a068186775dda15866858b869a163ab763ab780e03add862b98e80e03⟩,
⟨35,6,[w 26,w 12,w 1,w 4,w 0,w 3,w 2],hints 0x75a138f5d66721785d9c671c269d9c77613621dd759dd77640671c2671c36861a869a1685c6719a1671a1685da719a1685c628a0380e13791d675dd76bd9c6759d7a9dd6c9a1689a27d9f66f9be75a3d6721767217681a0776b86861a6861aa1e03caa03⟩,
⟨35,7,[w 12,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x1887d9f62c61384d887d9f65b61384dd68e1d6979f67da5e8e1fd759f675988ac1be7598b6f99c84d9c85df67da1784dfb671f6672179ea17672d86719c9e99c85f0685d9c7599c70a5e709c2759a76725e671dd7d9dd5ba1384d887d9f67761377588b21a07758b68188759d6775887756e62240c199c671dd709c27759c67306709c3686096861a7d9f686a097e1a17d9a18696e869a1621a1685886861a5ba1a68667685c6759c671a67719a1759a1c199c671a1761a16859c68706761da7196e719a1775a168588685c6775c628df67da0384e0380df680e9884e13622c8b220362e0380de479298759d6a59e475e03759d780daf6be2b6719c8adaf676036719da5a967aa03775dd80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 12,w 1,w 4,w 0,w 3,w 2,w 47],hints 0x7d9f66f9be8f5d675a3d8f5d6671c27099c6721785d9c671c269d9c682b8775a068238621a0681d5759a0671a0681c2685c6719a16861a869a1685c6719a1671a1685da681a1685c6e160380e872920380e38791d675dd76bd9c6759d6c1a06c9a1689a2⟩,
⟨35,7,[w 54,w 12,w 1,w 4,w 0,w 3,w 2],hints 0x1d68e1d6979f67da5e8e1fd759f67599c84d9c85df67da1784dfb671f66719c7599c70a5e709c2759a76725e671a07d9a05ba1384d887d9f6682136816e621d5621d6759a0621a0b7d9c671a0709a06819c682df709c2686096861a7d9f686a097e1a17d9a168667685c6759c671a67719a1759a1b7d9c671a1761a16859c686df761da719a0681a1621a1685a0685c65b9c6295f67da0384e0380df680eca84e1380de4792ca759d65bde475e03759d780daf6be2b6719c8adaf676036719db22c86c203681a080db26ca0f685a183db268a03685a25b6388e1887d9f62ce388e1887d9f69fd886f98b759bee05c270a7a6719c9e9c270adf6719ca59887758b681a05b9c671988685a15b9c671988685a1a5988a598b80e03⟩,
⟨35,6,[w 12,w 1,w 0,w 81,w 3,w 2,w 14],hints 0x213681be681886f9f68e9be775a08e9f68e9f6759be6819c681c2671f66a99c671c27099c671d87619c681a1685c6685f67e1a1685c6719a1685735b9a1671a1685da6c1a07da0380e3b80dbe23dbe80f115d6036bd9c6759d6c9a1689a2⟩,
⟨35,6,[w 18,w 12,w 1,w 0,w 3,w 2,w 14],hints 0x238775d5775be6f9f68e9be7099c671c3671f66a99c671c27099c719a1685c6685f67e1a1685c6719a1671a1685da7a9dd7da0380e3b80dbe241be6bd9c6759d6c9a1689a2681a07da3a7da3a759be671c2671c2685c6685c680d7580f11⟩,
⟨35,7,[w 12,w 1,w 0,w 3,w 2,w 14],hints 0x5b56eae213a75f6681a02d9be775be621d6681a0621d6775dd2d5be681a05b5be8e9be5b6407d9f65b6408e9fd5b5be7d9bec51c2681a0b659cb659cc519c681a0c51c2c51c3c519c89d9cc52187d9f6c521889daac519c7d99cc519c6f99cc51c2901c2c51c26f9a7c519c9019c5b9c6681a0621a1775a1621a1681a15cdc6775c65b5a1825a15b61a7d9f65b61a825f85b5a17d9a15b9a16f9a15cdc6759c65b9c66f9c65cda1759a1c53146719cc51a1761a1c51a1671a1c5314761daa7d75b3db0a7603681a0a7d6d7d9f6a7e038ea03a76037da03a7e9f8ea3ba7e03791e4a7e9f6f9bea7c92791d7a7e036f9bec52036bdafc522b6719cc522b6bd9dc52036719da7e036c9b2a7e0f685a1a7e0f6c9a2a7e03685a2⟩,
⟨35,6,[w 18,w 12,w 1,w 4,w 0,w 3,w 2],hints 0x6f9f68e1be671f67ed9c671c27099c776387d9dd755be775be671c2671c3685f67e1a1685c6719a1671a1685da719a1685c67da0380e3880dbe24dbe6bd9c6759d7a9dd6c9a1689a27da137da38759be671c2671c2681a0cb1dd685c6685c680f7d80eb0⟩,
⟨35,7,[w 12,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x188ae2137d98b7d9be2e1be75988759d6621d66f96f6f9be96dbe8f5f67da3d96dfd6f9f66f9c29e9c2672d96719c9e99c70b147099c89d9c85df67da1789dfb671f66719c6f99c70a3d709c26f9a76723d67188b3da0a758b681887d9f65b5885b96d6223a621d67596e6f9be621d67596e6f9bec519c67314709c2c519c67314709c27196e719a1619a168588685c65b9c6686096861a7d9f686a097e1a17d9a1685be685c6759c6719be719a1759a1c519c671a1761a16859c68714761da7196e719a1621a168588685c65b9c6622cfb3e0362e035b5f67da0396e0380df680e9f96e5c80de47929f6f9be251e475e036f9be80daf6be2b6719c8adaf676036719da769d80603a760380db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 37,w 12,w 1,w 0,w 3,w 2],hints 0x5b5be8e1be5b64084e135b6408e2405b5be84dbeb759c84d9cb76188e218b761884e18b759c8e19cb759c6f99cb75c2901c2b75c26f9a7b759c9019c5b5a184da15b61a8e21a5b61a84e1a5b5a18e1a15b9a16f9a15b9c6759c65b9c66f9c65b9a1759a1b76dd6719cb75a1761a1b75a1671a1b76dd761daaed6daee04ae20384e04aee03aee03aeebb84e13aee03791e4aeebb6f9beaec95791d7aee036f9beb76036bdafb762b6719cb762b6bd9db76036719daee036c9b2aee0f685a1aee0f6c9a2aee03685a25b69d5b9f6ae1a084da05b9a0759a05b9dd6f9be5b9dd759dd5b9a06f9a0b77636719cb75a0709a0b75a0671a0b76dd709c35b9dd685a15b9a0719a05b9a0685a15b9dd719c6aeda0aeda0ae18b80db0ae18bae18bae1a080da0⟩,
⟨35,6,[w 149,w 1,w 4,w 0,w 3,w 2],hints 0x792387923d7d9f68f6387f5e47d9e467627676177d9f685e277ed9d7d99d675e4675c28f5c2709e46dd9d8f59d681f66816d8e2045b5f67d9a08e1a0681e4681dd8f5dd775e4775a08f5a05b59d675a0709a06819d6816d709c368a0968a1a7d9f686a097e1a27d9a268a51689c6791c671a51719a2791a25b59d675a2761a26899d6896d761da719a0681a2775a2689a0689c6775c6a1e3884e037da0380e3880ecf7d9f680e3d6fb7d791bed063d8f603791e480dc270a2b6759d8adc270a036759d62ddd77603681a080ddd7758b681a080dc671a0f689a283dc671a03689a2⟩,
⟨35,6,[w 149,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x1f67d9e4792388f5fd675c27099d6761785d9d675c27099d681dd775a0682388e9a0681dd775a0675a0681c3689c6719a268a1a869a2689c6719a2675a2689da681a2689c6bd6038e20380e6080d6d8f6037099d7099d775a0775a0719a2719a2⟩,
⟨35,7,[w 12,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x16faf5f68e18b7d96db4dbe8f58b6f96d8e2388f56f8f56d5b5fd6727a671c2b69c270a7a7099cc799c6726c672178e21785e6c85d9c8e19c6726e671c28f5c270a6e7099c8f59c68188681dd5b9dd77588775a05b9a06825b6816d8e2385b65b8e9a08e1a06825e681dd8f5dd7765e775a08f5a0c799c671a0709a06819c6831e709c36856e685c6619c67196e719a15c5a16864d6861a8e21a86a4d869a18e1a168651685c68f5c671a51719a18f5a1c799c671a1761a16859c6871e761da719a0681a1775a1685a0685c6775c62f2a42ee0363a0380ea480ea46398e5b660982038e20380e6080ea48e23880ea480ea48f63d262a425e038f60380daf6be2b6719c8adaf676036719da86a16c203681a080db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 240,w 1,w 4,w 0,w 3,w 2],hints 0x75e6075e3d7d9f68f6607f5d77d9d767213672177d9f685e137ed9c7d99c671d7671c28f5c2709d76d99c8f59c681f66816d84e135b5f67d9a084da0681d7681dd8f5dd775d7775a08f5a05b59c671a0709a06819c6816d709c4686096861a7d9f686a097e1a17d9a168651685c675dc671a51719a175da15b59c671a1765a16859c6856d765db719a0681a1775a1685a0685c6775c6b3df67da0384e0380df680e8784e1380dd76fab08f5bea59d775e038f60380daf6be2b6719c8adaf676036719d62ddd6c203681a080ddd7758b681a080db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 28,w 12,w 1,w 4,w 0,w 3,w 2],hints 0x16d5b6428f56f8f56d7d9f667213672177d9f685e137ed9c7d99c6726e671c28f5c270a6e7099c8f59c681f66816d84e135b5f67d9a084da06825e681dd8f5dd7765e775a08f5a0b799c671a0709a06819c682de709c3686096861a7d9f686a097e1a17d9a168651685c68f5c671a51719a18f5a1b799c671a1761a16859c686de761da719a0681a1775a1685a0685c6775c65b5f67da0384e0380df680ec084e1380ec080ec08f63d5bec0266038f60380daf6be2b6719c8adaf676036719daf6bd6c203681a080db26ca0f685a183db268a03685a2a856f8e18b7d9f6a2d6d6f98b8f5bed91c270a7a6719c9e9c270ade6719c5b9dd77588681a0621dd7756e681a05bdc67196e685a15b9c671986685a163ac063ac080e03b016f2f98e80e03⟩
]
def nb6 : Array Node := #[
⟨35,8,[w 12,w 1,w 4,w 0,w 3,w 2],hints 0x5b5be8e1be2fe3d7d9f62f63d8e1fd5b5be7d9be9e99c84d9c9ea177d9f69ea1784dfb9e99c7d99c9e99c6f99c9e9c28f5c29e9c26f9a79e99c8f59c5b5a07d9a05b8ba84e132e4b77d9f65b5a084da02d1a0759a05b9dd6f9be2c9dd759dd5b9a06f9a09ea7a6719c9e9a0709a09e9a0671a09ea7a709c35b5a1825a12c21a7d9f65ba1a825f85b5a17d9a15b9a16f9a12b5c6759c65b9c66f9c62b1a1759a19ea7a6719c9e9a1761a19e9a1671a19ea7a761da5b9c6681a05b9a1775a15b9a1681a15b9c6775c6638a67d9f663a0384e0363a037da036398e84e1363a03791e46398e6f9be6389c791d75b6036f9be5b6036bdaf6162b6719c6162b6bd9d5b6036719d62d8b62db062e03681a05ba036c9b25b60f685a15ba0f6c9a25b603685a2⟩,
⟨35,7,[w 1,w 239,w 4,w 0,w 3,w 2],hints 0x5b5be8e1be5be3d7d9f65be3d8e1ec5b5be7d9be9ed9c84d9cdda177d9f69ee1784dfbdd99c7d99c9ed9c6f99cdd9c28f5c29edc26f9a7dd99c8f59c5b5b07d9b05ba0184e045ba017da015b5b084db05b9b0759b05b96e6f9be5b96f759d69fdb06f9b0dda016719c9edb0709b09edb06719cdda01709c25b56d9725c5ba037da035ba03972035b56d7d9f65ba03759d79fd8b6f9be9fd8b759d69fe036f9bedda036719d9ee2b6bd9d9ee2b6719cdda036bdaf63ab0639a09fe036c1a05b5a1825a15ba1a7d9f65ba1a825f85b5a17d9a15b9a16f9a15b9c6759c65b9c66f9c65b9a1759a1ddb766719c9eda1765a19eda1671a1ddb76765db5b9c66c1b05b9a1805a15b9a16c1a15b9c6805c65b9b283da25b9a180da25b9a183da15b9b280db2⟩,
⟨35,6,[w 210,w 1,w 0,w 3,w 2],hints 0x5b5be8e1be5b6407d9f65b6408e1fddb1be7d9bed7d9d84d9d5b6187d9f6d7e1884dfb5b59d7d99dd7d9d6f99d5b5c2901c2d7dc26f9b65b59d9019d5b5a2825a25b61a7d9f65b61a825f85b5a27d9a25b9a26f9a25b9c675dc65b9c66f9c65b9a275da25b56d6759dd7da2765a2d7da2675a25b56d765dbaeda07d9a0aee0384e045b6037da03aeda084da05b9a075da05b9dd6f9be5b9dd75ddd5b9a06f9a05b6036759dd7da0709a0d7da0675a05b603709c45b9dd689a25b9a0719a05b9a0689a25b9dd719c6⟩,
⟨35,7,[w 1,w 4,w 0,w 3,w 238,w 2],hints 0x63ad363a13a2e037da035b5be5b5be5b63c7d9f65b63c5bdfda2dbe7d9bea2dbe62dbe5b63c80e03a2e3c62e3ca2dbe80dbea0d9d87d9ddfa167d9f6a0e1687dfbdf99d7d99da0d9d8ad9ddfa1680e03a0e168ae16df99d80d9da0d9d6f99ddf9c28f1c2a0dc26f9b6df99d8f19d5b5a07d9a05b60187e045b6017da015b5a087da05b5a080da05b56d5b8c25b56d80e035b5a05b5a05bda075da05b9dd6f9be5bddd75ddd5b9a06f9a0dfa016759da0da0709a0a0da0675a0dfa01709c45b5a2825a25b6197d9f65b619825f85b5a27d9a25b5a283da25b61980e035b61983e0f5b5a280da25b9a26f9a25bdc675dc65b9c66f9c65bda275da2dfb7e6759da0da2765a2a0da2675a2dfb7e765db5b9c6681a05b9a2775a25b9a2681a25b9c6775c6⟩,
⟨35,7,[w 40,w 41,w 1,w 4,w 0,w 3,w 2],hints 0x1bd8e1bd8f1f67da3c8e1ec6f5f66f59c89d9c859f67da1689dfb671f66719c6f59c70a3c709c26f5a76723c6719f7d99f80638806017da0167e3867d9f7599f775bd6f5dd759dd67dbd67e016719c67dc267d9f6719f805c27118661a0886586865867d9f6865bd6f56f759d65b9bd6f619759d6d599c67219765d98659c67356765d98659f67e32775dd8c99f67e19775dd5b5f67da038e20380df680eb78e238adab66fa036f5be80daf6be2b6719c8adaf676036719d5b9b06c20367d9f80db0682b767da080e2380e0f8660f83e238160386603a71868258b7d9f65bdbd6f586759d65bdbd6f586759d6d859c672ad765d9ab59c67356765d95b99f67d86775dd5b99f67d86775dda15866858b865a163ab763ab780e03add865bd8e80e03⟩,
⟨35,6,[w 26,w 41,w 1,w 4,w 0,w 3,w 2],hints 0x75a128f1d6672168599c671c269d9c77601805dd759dd77601671c2671c468619865a1685c6719a1671a1685db719a1685c687e0380e1375dd76bd9c6759d805dd80ddd6c9a1689a27d9f66f5bd75a3c672166721667d9f776016861968619cf603a2e03⟩,
⟨35,7,[w 41,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x16d7d9f631612849727d9f65b612849d68e1d6979f67da5e8e1ec759f67596eac1bd7598b6f59c8499c859f67da16849fb671f667216ab616673536719cab59c85b098599c7599c70a5e709c2759a76725e671dd7d9dd5ba12849727d9f6776127756fb219f7758b67d6f759d67756e7756e5ba40c259c671dd709c27759c67309709c468609686197d9f6866097e1a17d9a18656e865a15b9a16856e686195ba1968667685c6759c671a67719a1759a1c259c671a1765a16859c68709765db7196e719a1775a16856e685c6775c65bdf67da0384a0380df680e9884a13a598b62e03a5a0380d8b80e98ac2b0a5a9675e03759d780daf6be2b6719c8adaf676036719d5ba985be03775dd80e9880e98775dd80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 41,w 18,w 1,w 4,w 0,w 3,w 2],hints 0x6f5f68e1bd671f67ed9c671c27099c77601805dd751bd775bd671c2671c4685f67e1a1685c6719a1671a1685db719a1685c67da127da38759bd671c2671c267d9f805dd685c6685c67da0380e386f9be6bd9c6759d805dd80ddd6c9a1689a262e0380f88⟩,
⟨35,7,[w 41,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x16eae2127d98b7d9bd31dbd7596f759d65c9d66f56f6f5bd971bd8f1f67da3c971ec6f5f66f5c2ab5c2673546719cab59c70b1a7099c89d9c859f67da1689dfb671f66719c6f59c70a3c709c26f5a76723c6716db3d9f8058b67d6d7d9f68056e8056d5b63b805d67596e6f5bd5c9d675a016f5bd8059c6722a709c28a99c67201709c27196e719a1619a16856e685c65b9c668609686197d9f6866097e1a17d9a1685bd685c6759c6719bd719a1759a1c699c671a1765a16859c6871a765db71a0d719a1805a16860d685c6805c65ca9f5be0363a0380e9f80e9f6398e5b5f67da039720380df680e9f9725ca769d6fa036f5be80daf6be2b6719c8adaf676036719d5ba0180603a7e0380e0180e9fa7e9f80db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 41,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x16faf5f68e18b7d96db4dbd8f18b6f56d8e2388f16f8f16d5b5ec672ad671c2d55c270aad7099cc899c6726c672168e21685a6c8599c8e19c6726d671c28f1c270a6d7099c8f19c67d7267ddd5b9dd775727759f5b99f67e5c67e018e2018065c8059f8e19f67e5e67ddd8f1dd7765e7759f8f19f8059c6719f7099f67d9c67e01709c46856e685c6619c67196e719a15bda16864d686198e2198664d865a18e1a168650685c68f1c671a50719a18f1a1c899c671a1765a16859c68722765db7199f67da1775a16859f685c6775c6a858b62e03a860380d8b80ea4b4ed35b6a45be038e20380ea480ea48e238a86a18f6038f20380daf6be2b6719c8adaf676036719d5bdb06c20367d9f80db0682a467da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 41,w 1,w 4,w 0,w 3,w 2],hints 0x5b5bd8e1bd5be3c7d9f63263c8e1ec5b5bd7d9bdab59c8499cab6167d9f6ab616849fbab59c7d99cab59c6f59cab5c28f1c2ab5c26f5a7ab59c8f19c5b59f7d99f5ba0184a01322017da015b59f8499f5bd9f7599f5b9dd6f5bd319dd759dd5b99f6f59fab6016719cab59f7099fab59f6719fab601709c45b5a1825a1312197d9f65ba19825f85b5a17d9a15b9a16f5a15bdc6759c65b9c66f5c65bda1759a1ab6ad6719cab5a1765a1ab5a1671a1ab6ad765db5b9c667d9f5b9a1775a15b9a167da15b9c6775c6638c37d9f663a0384a0363a037da036398e84a1362d8b62dbe62e036f5beab6036bdafab62b6719cab62b6bd9dab6036719d638c16c1b063a0367d9f63a036c1a06398e67da063a036c9b263a0f685a163a0f6c9a263a03685a2⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 237,w 2],hints 0xb4e388e20384e0380e3880e8b84df675e3875e5e84e1397a387b1d784dd75bb956f9d780dbe67613676178e21785e136e99d8e19d85e2b85d9d80d9d6762b6761780e03675d7675c2979c2709d76d99d9799d7765c7760184e048065c805dd84ddd80603681ddbfda07760377601dc201805d775ddd5b9dd775d7776015ba018059d675dd709c27759d67601709c468a1368a1a8e21a86a13869a28e1a286a0f815a280da268a0f68a1a80e0368a67689c675dc671a67719a275da25b99d675a2765a26899d68970765db71a0d719a2775a268a0d689c6775c6⟩,
⟨35,6,[w 61,w 1,w 0,w 3,w 17,w 2],hints 0x5b6388120184e04806388056d84e1375e3875e5e84e1397a387f1d784dd75bb626f9d7805be67613676178e21785e136e99d8e19d85e2a85d9d8059d6762a6761780601675d7675c2979c2709d76d99d9799d68a1368a1a8e21a86a13869a28e1a286a0d835a2805a268a0d68a1a8060268a67689c675dc671a67719a275da2e959d675a2765a26899d68ba5765db7765c7760384e0380e5c80ddd84ddd5caca681dd805a080dd775ddd5b9dd775d7776035ba0380d9d675dd709c27759d67603709c4775a268a0f719c683da2689dd719c6⟩,
⟨35,6,[w 61,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x21384dbe6fa388f5ec675c27099d6761785d9d675c27099d5ca018056e97201806388063d97a01675c2675c2689c6719a268a1a869a2689c6719a2675a2689db719a2689c6d460380f8e9720380e3880e3d97a03675c2675c2681a0689c6689c6⟩,
⟨35,6,[w 28,w 61,w 1,w 4,w 0,w 3,w 2],hints 0x2428f613676176e99d675c27099d81204806138063d97a01675c2675c268a1a869a2689c6719a2675a2689db719a2689c6af60380df680e3d97a03675c2675c2681a0689c6689c68e2136f9be7099d7099d5ba015ca01719a2719a2e5603e4603⟩,
⟨35,7,[w 61,w 1,w 4,w 0,w 3,w 2],hints 0x5b5be8e1be33a3d84e133363d8e1ec5b5be84dbeabd9d84d9ddca178e217abe1784dbadc99d8e19dabd9d6f99ddc9c28f5c2abdc26f9b6dc99d8f59d5b56d97204ae20184e045ba01972015b56d84e135ba0175dd75b96e6f9be5b8cc75dd75ba016f9bedca016759dabe2a709c2abe2a6759ddca01709c25b5a284da25ba1a8e21a5ba1a84e1a5b5a28e1a25b9a26f9a25b9c675dc65b9c66f9c65b9a275da2dcb726759dabda2765a2abda2675a2dcb72765db5b9c6835c65b9a2805a25b9a2835a25b9c6805c6ae18b9725cae20384e035ba0397203ae18b84df65ba0375dd75b96e6f9be5b8cb75dd75ba036f9bedca036759dabe2b709c2abe2b6759ddca03709c263a87639a0ae203805a05ba03689a25ba0f719c65ba0f689a25ba03719c6⟩,
⟨35,6,[w 251,w 1,w 4,w 0,w 3,w 24,w 2],hints 0x1f680e0384e3884dfd7f5d775d9d859ba6759d709c26759d709c2675a080601681a0775dd681a0775dd6819d681a0711a286619689a280e0568a3d945a2675a2689d9681a2689dd936139361383e039463d9463d7099d7099d835a0835a0719a2⟩,
⟨35,6,[w 294,w 1,w 4,w 0,w 3,w 24,w 2],hints 0x1f680e0384e3884dfd7f5d775d9d859ba6759d709c26759d709c2675a080601681a0775dd681a0775dd6819d681a0711c688e1371a0e71a0388dc671a23675c6675db681dd681c684e3884e3883e03a523d675c2675c2681dd681dd689a2⟩,
⟨35,5,[w 1,w 4,w 0,w 42,w 24,w 2],hints 0x6fa0380dbe8e23d7f5fd6f9d76fa03676168599d675c26d99d8599d6761668201805a0681be775a0805a068201675a0681c471a19865c66f9c671a03689a271a19675c6675db681dd681c6⟩,
⟨35,6,[w 40,w 1,w 4,w 0,w 3,w 24,w 2],hints 0x1f680e03ada388f5fd7f5be6f99d85a166759d709c26759d709c2675a080601681a0775dd681a0775dd6819d681a0712118663883e03816038663d8fe19675d9675d9681dd681dd84e13d4203d2a035be3d34a3d675d9675d9681dd681dd689a2⟩,
⟨35,6,[w 1,w 4,w 0,w 24,w 17,w 2],hints 0x5b5fd7f63d84e138f5fd7f56d84e1375dfd75e0384e0380dfd80dd784dd75ba3d6f9d7639be75e3d75e9863b3967613676167f5fd85a136e99d7f59d85a6e8599d8f59d6766e676168f616675d7675c280dc2709d76d99d80d9d775fd7756e84dfc5c9fd7f5dd84ddd5bf23681dd8f5a05c9d775ddd5b9dd775d77756e5ba40e8d9d675dd709c27759d677a3709c468a0c68a197f5fd8660c7fda27f5a286651865a28f5a268a5168a198f61968a0f689c675dc671a0f719a275da2e8d9d675a2765a26899d68ba3765db7196e719a2775a26896e689c6775c6⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 24,w 17,w 2],hints 0x23884e3884df680e0384f9580e03ce63884dfd7f63d8f5d775d9d859ba676166759d8599d709c26759d709c2675dd84e3b775a068203775dd5b96f7756e675c2675c468a19865a2865a268a19689c6719a2689c6719a2675a2689db719a2689c6⟩,
⟨35,6,[w 54,w 1,w 4,w 0,w 24,w 2],hints 0x75dfd75e0384e0380dfd80dd784dd767613676167f5fd85a136e99d7f59d675d7675c280dc2709d76d99d80d9d681fd6820184e01805fd805a084da0681d7682015b9d5805d775da05b9a08059d675a0709a06819d68201709c268a0c68a197f5fd8660c7fda27f5a268a0f689c675dc671a0f719a275da2e919d675a2765a26899d68ba4765db719a0681a2805a2689a0689c6805c65b6388e23d7f5fd8f6388f56d7f5fda096e6fa3d75dbe8f5c270a6e6759d9b9c270a3d6759dc056f7763d681a08f5c671a51689a2945c671a3d689a2⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 24,w 293,w 2],hints 0x23884e3884df680e0384f9580e3884dfd7f6b38f5d775d9d859ba676166759d8599d709c26759d709c2675dd80601775a0682037756e805dd77601675c2675c468a19865a2865a268a19689c6719a2689c6719a2675a2689db719a2689c6⟩,
⟨35,6,[w 292,w 1,w 4,w 0,w 3,w 24,w 2],hints 0x1f680e0384e3884dfd7f5d775d9d859ba6759d709c26759d709c2675a084e5c6820080da06823d5c9a0675a0681c268a19865a2689c6719a2689c6719a2675a2689db681a2689c68e2138e213bd6038f58e8f7237099d7099d775a0719a2719a2⟩,
⟨35,5,[w 18,w 1,w 4,w 0,w 24,w 2],hints 0x6fa0380dbe676166e99d675c27099d77601805dd755be775be675c2675c468a19865a2689c6719a2675a2689db719a2689c67f5fd8f63880dbe75dbe675c2675c2681a0805dd689c6689c6⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 24,w 2,w 14],hints 0x21384f9580e03d19f680e03a74d98f63d5be5c8f5fd7f5be6f9c26759d7099d859ba6759d709c26759d709c2675a06825c8063b80e0180d6e8063d5ca01675c2675c2719a2689c668a19865a2689c6719a2689c6719a2675a2689db719a2689c6⟩,
⟨35,7,[w 1,w 4,w 0,w 3,w 24,w 2],hints 0xa858b8e1f65be0384e03a86038e203a858b84e135b56d8e2385be3d84e13a863d8e1fd5b56d84dfd6398eb4dbea863d80dbea659d84d9dce2168e216a661684dbace19d8e19da659d8ad9dce1c280dc2a65c28adc2ce19d80d9da659d9b99dce1c28f5c2a65c29b9c2ce19d8f59d5b5a0971a05ba0184e0136a01972015b5a084da0361a080da05b9dd5b9dd35ddd80ddd5b9a05b9a05bda0359a05b9dd8f5dd355dd351dd5b9a08f5a0ce2016759da65a0709a0a65a0675a0ce201709c45b5a284da234e198e2195ba1984e195b5a28e1a25b9a283da2345c680dc65b9c683dc6341a280da25b9a2945a25bdc68f5c65b9c6945c65bda28f5a2ce3386759da65a2765a2a65a2675a2ce338765db5b9c6681a05b9a2775a25b9a2681a25b9c6775c6⟩,
⟨35,6,[w 1,w 291,w 4,w 0,w 3,w 2],hints 0x75e3875e3c84e138f238831d784dd767613676168e21685a136e99d8e19d675d7675c28f1c2709d77099d8f19d6825c6820184e018065c805a084da0681d7681dd8f1dd775d7775a08f1a08059d675a0709a06819d68201709c462e4d7da0384e0380e4d80d8b84e1380e476fad375dbea86478f60375dd780dc270a2b6759d8adc270a036759d5ba0180603681a080e0180d6e681a068a1368a198e21986613865a28e1a268a516896f75dd75ba518f9a275da25b99d675a2765a26899d68971765d9865a0681a2775a2689a068a19775dd68a0f68a2380dc688e0f815a280da2⟩,
⟨35,6,[w 13,w 1,w 32,w 0,w 3,w 2],hints 0x75e3875e3c84e138f2387b1d784dd767613676168e21685a136e99d8e19d675d7675c48f1c4711d76d19d8f19d6824f6820184e018064f805a084da0681d7681dd8f1be775d7775a08f1a08059d675a0859a06819d6820185a0168a1368a198e21986613865a28e1a268a526896f75dc05ba528f9a275da2e759d675a2765a26899d68b9d765db865a0681a2775a2689a068a19775dde7b257da0384e0380e4780f2575dd75be478f60375dd780e2280e2b6759d8ae2285e036759d5ca0180603681a080e0180f25681a080e2380e0f689a283e2381603689a2⟩,
⟨35,6,[w 13,w 1,w 4,w 0,w 3,w 2,w 59],hints 0x84e136f9be8f1d775e3c8f1d7675c27099d676168599d675c27099d68201805a068201805a0681dd775a0675a0681c4689c6865a268a19865a2689d78f9a2675a2689d9681a2689dde36039520380dd78f5d780d9d85d9d805a080da080da2815a2⟩,
⟨35,7,[w 13,w 31,w 1,w 4,w 0,w 3,w 2],hints 0x1d78e1d78f21384e3c8e1ec75e1375d9d84d9d85a3885a1684dba676386759d75d9d70a3c709c275dc26763c675a0971a080613806019720168213681a075da07763c775dd75ddd6823c682016759d681c2681a0675a0805c2711a284da2866388661984e1968a38689a25b9a25bdd775d6e5ba3eb859d675a2765a26899d68ae1765d9865a0681a2775a2689a068a19775dd5b64d9358684e1337a4d9356d84e13b196e6f98b75dbeb89c270a866759da19c270ae16759d5b96e5b96e681a05b96f3756e681a0ab16f7198b689a29f67d7da0384e0380e4780e7e75dd75be478f60375dd780e2280e2b6759d8ae2285e036759d5ba0180603681a080e0180e7e681a080e2380e0f689a283e2381603689a280e7e80e7e6398e5be7e3720363a03⟩
]
def nb7 : Array Node := #[
⟨35,7,[w 76,w 13,w 1,w 4,w 0,w 3,w 2],hints 0x1d78e1d78f21384e3c8e1ec75e1375d9d84d9d85a3885a1684dba676386759d75d9d70a3c709c275dc26763c675a0971a080613806019720168213681a075da07763c775dd75ddd6823c682016759d681c2681a0675a0805c2711c684dc65c6388e16e84e1371a387196e5b9bc7196e7196f75dd7b999d675c6765c67199d676e6765db719a06816e775dd5b9a0681c6775c6ab2ac7da0384e0380e4780eae75dd75be478f60375dd780e2280e2b6759d8ae2285e036759d5ba0180603681a080e0180eae681a080eae80e0f719c683eae83e03719c65b61384d868e2385be1384d6d8e238a4d6e6f98b75dbed619d67686709c2a199d676e6709c25b9a06816e775dd5b9a06816e775dd9f56f6898b719a263a0f83eae80e03aba0f83d8e80e03⟩,
⟨35,6,[w 13,w 1,w 4,w 0,w 3,w 42,w 2],hints 0x8e39084e136fa4a8e1be75dbe676168599d8599d67616675c26d99d68201805a0805a068201681be775a0675a0681c471a19865c6689a271a196f9c671a19675c6675db681dd681c67da0380ed3d2a0380dbe349be80d9d85d9d805a080da080dc6815c6⟩,
⟨35,7,[w 40,w 13,w 1,w 4,w 0,w 3,w 2],hints 0x1be8e1be8f16f90a3c8e1ec6f96d6f99d9b19d85a3885a169b216676386759d6f99d70a3c709c26f9b66763c675a0971a080638806019720168238681a075da0775be6f9dd75ddd681be682016759d681c2681a0675a0805c27118661a1186586865868e238865be6f97175dd75b9be6fa1975dd7b9d9d67619765d98659d676e7765d9865a068232775dd8c9a068219775ddadab67da038e20380e4780eb76f9be34e478f6036f9be80e2280e2b6759d8ae2285e036759d5ba0180603681a080e0180eb7681a080e2380e0f8660f83e238160386603a718684d8b8e2135bdbe6f98675dd7385be6f98675dd7d819d67686765d9a199d676e7765d95b9a068186775dd5b9a068186775dda15866898b865a2a7186a718b80e03⟩,
⟨35,6,[w 246,w 1,w 4,w 0,w 3,w 2],hints 0x75e3875e4784e1391e387b1d784dd767613676178e21785e136e99d8e19d675d7675c291dc2709d76d99d91d9d7765c7760184e048065c805dd84ddd805d775ddd91ddd775d77760191e018059d675dd709c27759d67601709c468a1368a1a8e21a86a13869a28e1a268a57689c675dc671a57719a275da25b99d675a2765a26899d68970765db71a0d719a2775a268a0d689c6775c662e388e20384e0380e3880d8b84df680dd76fb9591dbecf5d775e0391e0380d9d6762b85e178ad9d6760385e03a1ddd68203805a080ddd776b88060180da268a0f86a0583da268a0386a03⟩,
⟨35,6,[w 26,w 13,w 1,w 4,w 0,w 3,w 2],hints 0x75e138f1d7676168599d675c26d99d77601805dd75ddd77601675c2675c468a19865a2689c6719a2675a2689db719a2689c687e0380dd78f5d780d9d85d9d805dd80ddd80da2815a28e2136f9be75e3c6761667616681a07760168a1968a19d2e03⟩,
⟨35,7,[w 13,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x16d8e2383921384d728e2385b61384dd78e1d797a1384e5e8e1ec75e1375d6eac1be75d8b6f99d84d9d85a3885a1684dba6763867616a1a16676e36759da199d85b078599d75d9d70a5e709c275db66765e675dd971dd5ba1384d729723b776137756fb21a07758b6816f75dd77756e7756e5ba40c1d9d675dd709c27759d67707709c468a1368a198e21986613865a28e1a28656e865a25b9a26896e68a195ba1968a67689c675dc671a67719a275da2c1d9d675a2765a26899d68b07765db7196e719a2775a26896e689c6775c6a5a967da0384e035ca9838e0363a0380e9880e986398e80e9880e9875dd7356983520375dd780e2280e2b6759d8ae2285e036759d5ba9833203775dd80e9880e98775dd80e2380e0f689a283e2381603689a2⟩,
⟨35,6,[w 290,w 1,w 4,w 0,w 3,w 2],hints 0x75e3875e3d84e138f6387b1d784dd767613676168e21685a136e99d8e19d675d7675c28f5c2709d76d99d8f59d6825c6820184e018065c805a084da0681d76816e8f5d55bdd775da08f5a08059d675a0709a06819d68201709c268a1368a198e21986613865a28e1a268a51689c675dc671a51719a275da25b99d675a2765a26899d68970765db719a0681a2805a2689a0689c6805c662e387da0384e0380e3880d8b84e1380e3d6fad375dbea863d8f60375dd780dc270a2b6759d8adc270a036759dae20180603681a080e0177687681a080dc671a0f689a283dc671a03689a2⟩,
⟨35,6,[w 13,w 1,w 4,w 0,w 3,w 2,w 47],hints 0x84e136f9be8f1d775e3c8f1d7675c27099d676168599d675c26d99d68201775a068201805a0681d575da0675a0681c2689c6719a268a19865a2689c6719a2675a2689db681a2689c6e620390e0380dd78f5d780d9d85d9d805a080da080da2815a2⟩,
⟨35,7,[w 54,w 13,w 1,w 4,w 0,w 3,w 2],hints 0x1d78e1d797a1384e5e8e1ec75e1375d9d84d9d85a3885a1684dba676386759d75d9d70a5e709c275db66765e675a0971a0806138060197201682136816e5b9d55bdd775da05b9a08059d675a0709a06819d68201709c268a1368a198e21986613865a28e1a268a67689c675dc671a67719a275da2ba59d675a2765a26899d68ae9765db719a0681a2805a2689a0689c6805c6b22c87da0384e0380eca80eca75dd75beca35a0375dd780e2280e2b6759d8ae2285e036759d5ba0180603681a080e0180eca681a080e2380e0f689a283e2381603689a25b6388e16f84e1339e388e16d84e139fd6e6f98b75dbee09c270a866759da19c270ae96759da596f7758b681a05b9c67196e689a25b9c67196e689a263aca63aca80e03b296f3998e80e03⟩,
⟨35,6,[w 28,w 13,w 1,w 4,w 0,w 3,w 14],hints 0x90a138f2137099d675c2675c27099d681a08063c90201675c2675c2719a2689c6689c6719a2675a2689db719a2689c687e0380e3c8f60380d9d7ed9d8060380f1280da27e1a2d36138e2136f9be7099d7099d8ee0197201719a2719a298203⟩,
⟨35,6,[w 18,w 13,w 1,w 4,w 0,w 3,w 2],hints 0x6fa428e1be676166e99d675c27099d77601805dd755be775be675c2675c468a19865a2689c6719a2675a2689db719a2689c67da0380dbe365be80d9d85d9d805dd80ddd80da2815a284e13d363875dbe675c2675c2681a0805dd689c6689c680f9580ed3⟩,
⟨35,7,[w 13,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x16eae2139718b84dbe3a9be75d6f75dd75c9d76f96f6f9be971be8f0e98f23c971ec6f96d6f9c2a19c2676e46759da199d70b187099dc619d85a5c85a16c61ba6765c6759d6f99d70a3c709c26f9b66763c6756db3da08058b6816d9725c8056e8056d5b63b805d775d6e6f9be5c9d775e016f9be8059d6762a709c28a99d67601709c27196e719a2619a26896e689c65b9c668a6668a199721986666865a2971a2689be689c675dc6719be719a275da2c619d675a2765a26899d68b18765db71a0d719a2805a268a0d689c6805c65cab8ae20362e03a769d7da039720380e4780e9f6f9be36a478f6036f9be80e2280e2b6759d8ae2285e036759d5ba0180603a7e0380e0180e9fa7e9f80e2380e0f689a283e2381603689a2⟩,
⟨35,7,[w 13,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x16faf6138e18b84d6db4dbe8f18b6f96d8e2388f16f8f16d5b5ec67686675c2b95c270a867099dc819d6766c676168e21685a6c8599d8e19d6766d675c28f1c270a6d7099d8f19d68172681dd5b9dd77572775a05b9a06825c682018e2018065c805a08e1a06825e681dd8f1dd7765e775a08f1a08059d675a0709a06819d68201709c46896e689c6619c67196e719a25c5a268a4d68a198e2198664d865a28e1a268a50689c68f1c671a50719a28f1a2c819d675a2765a26899d68b20765db719a0681a2775a2689a0689c6775c65bebdaf60362e03a86a190e038e20380e4780ea48f23ca86478f6038f20380e2280e2b6759d8ae2285e036759d3360180603681a080e0180ea4681a080e2380e0f689a283e2381603689a2⟩,
⟨35,7,[w 28,w 13,w 1,w 4,w 0,w 3,w 2],hints 0x16d5b6428f16f8f16d84e136761367616ba21685a136e99dba19d6766d675c28f1c270a6d7099d8f19d6816d6820184e01804e9805a084da06825e681dd8f1dd7765e775a08f1a08059d675a0709a06819d68201709c468a1368a195be1986613865a25b5a268a50689c68f1c671a50719a28f1a2ba19d675a2765a26899d68ae8765db719a0681a2775a2689a0689c6775c6af6bd7da0384e0380e4780ec08f23c5be478f6038f20380e2280e2b6759d8ae2285e036759d33a0180603681a080e0180ec0681a080e2380e0f689a283e2381603689a2a856f8e18b84e13a2d6d6f98b8f1bed95c270a866759da19c270ae86759d5b9dd7756f681a05c9dd7756e681a05bdc67196e689a25b9c671986689a2a856fa858b80e03⟩,
⟨35,8,[w 13,w 1,w 4,w 0,w 3,w 2],hints 0x5b5be8e1be3b63c84e133b23c8e1ec5b5be84dbea199d84d9da1a168e216a1a1684dbaa199d8e19da199d6f99da19c28f1c2a19c26f9b6a199d8f19d5b5a0971a05ba0184e013ae01972015b5a084da03a1a075da05b9dd6f9be395dd75ddd5b9a06f9a0a1a016759da19a0709a0a19a0675a0a1a01709c45b5a284da238a198e2195ba1984e195b5a28e1a25b9a26f9a2381c675dc65b9c66f9c637da275da2a1a866759da19a2765a2a19a2675a2a1a86765db5b9c6681a05b9a2775a25b9a2681a25b9c6775c662d8b62df662e0384e0363a0391e036398e6f9be638db91e3d63a036f9bea1a0388a03a1a2b6759da1a2b88a17a1a036759d638cf8060163a03681a063a03806036398e681a063a0388e0363a0f689a263a0f88e0563a03689a2⟩,
⟨35,6,[w 35,w 5,w 1,w 4,w 0,w 152,w 2],hints 0x6f6428ddbd672168599c6f59c6721677201805dc67d9f771bd671a4671c371619865c5685a1715d6671a5671da6a1a8809c590e0380e3872dbd6f9be6bd9c6759d7a9dc775dd73dc5719c67d9f6619bd8f1bd8599c8599c805dc805dc865c5865c580f1380e67⟩,
⟨35,6,[w 5,w 1,w 4,w 0,w 3,w 2,w 232],hints 0x7d9f66f5bd8de097f5fd6319c67182672096b19c671c169d9c67d9f7716e77201805dc805dc77201671c1671c3685a171586716197e1c5865c571619671c5671da715dc809c562e0380d8e8260380e3880e3c8f6036bd9c6759d7a9dc775dd73dc5719c6⟩,
⟨35,6,[w 289,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x909f68f1f6671f67ed9c671c169d9c77201805dc805dc77201671c1671c3715f6865c5865c571619671c5671da715dc809c57da0380e1380e3c8f6036bd9c6759d7a9dc775dd73dc5719c6825f66f5bd61a3c672166721667d9f77201685a17161963a0362e03⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 152,w 2],hints 0x5b609824f17d9f63c2098256d7d9f63be378de677d9f699e378316f7d9f6627876f66762dbd67212672167d9f685a127ed9c7d99c8598c8599ccd99c6718c67216cda1667313671c199dc17071369d9c99d9c771f67720184a01805f6805dc849dc806c867ddce2d9f7729677201bce0180667805dc5b9dc77267772015ba018059c671dc705c17719c67201705c371609716197d9f686609825c57d9c5866c6685c5e29a17169371619baa1986667865c5625c5716677161962619cd99c671c5761c57159c67336761da7156e7156e771dc5b96e809c5771c5cd1f67da0384a0380df680d6e84a1380d8b80e0fcd20f83d8b83e03cd20380f1380d6e99e67cd313cd20399e0380daf6be2b6719c8adaf676036719dcd1ea7aa03771dc80dea7756e771dd80dcf73e0f715c583dcf71a03715c6⟩,
⟨35,6,[w 288,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x6f6098ddbd672096b19c671c17059c77201805dc759bd771bd671c1671c3716197e1c56f5c5715d6671c5671da715dc809c58260380e3872dbd6f9be6bd9c6759d7a9dc775dd73dc5719c67d9f6826378f1bd671c1671c167d9f805dc685a1865c580d8b80d8e⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 287],hints 0x61b8c7da0962df66f4f36f63c5be3c8f0f08f1bd5bdbd6f6656f63c826098f265831bd825bd7058c7059cd119c6718c671c1d11c16731c672168260985b1c6b19c8259c671bd671c18f1c1705bd69d9c8f19c772cf67e01e599f8069d805dcbd1dc77209772015ba0180609805dc5b9dc805d6759dc6f5bd771d6772016f5bd8059c671dc705c17719c67201705c1716ce68619e4da18669c865c5bb5c5716097161961a19866097e1c5619c5865bd6f5c5759c5715bd71619759d6d119c671c5761c57159c67344761d87160d71632771dc8ca0d809c5771c5d0d8b62e03d0e0380d8b80d6ed0d8ed0e09826039960380e0980d6e9966680dcb72d6e6f5bdd0dcb6fa036f5be80daf6be2b6719c8adaf676036719dd0dea7aa03771dc80dea7756e771dd80dcf73e0f715c583dcf71a03715c6⟩,
⟨35,6,[w 286,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x8de097f5fd672096b19c671c169d9c67e018059f67ddc7719f6719f67dc168608825a1685c5715a1671a1685d867da1685c58260380e3880e3c8f6036bd9c6759d6c19f681a06c9a1689a27d9f68de096f5bd8f2677059c7059c7719f7719f715a1715a180e0f80e0f⟩,
⟨35,7,[w 5,w 25,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f66f5bd8de3c7f59c705c16719c85a166719c705c167173771dc5b9dc8060177201771dc8059c7059c7056e715c5625c58661971619715c58659c7159c761c5772023d5863c189996379963799e3c99e3c671c1671c167d9f685a19e20380e7990e0380e3880e3c8f6036bd9c6759d7a9dc775dd73dc5719c680e0f83e03⟩,
⟨35,6,[w 5,w 252,w 1,w 4,w 0,w 3,w 2],hints 0x6f609831bd672096b19c671c169d9c77201805dc759bd771bd671c1671c1716197e1c56f5c5715d6671c5671d8715dc809c57d9f68263799dbd8f1bd671c1671c167d9f805dc685a1865c58260380e3872dbd6f9be6bd9c6759d7a9dc775dd73dc5719c662e0380d8e⟩,
⟨35,7,[w 35,w 5,w 25,w 1,w 4,w 0,w 3,w 2],hints 0x90a376f59c85a166719c705a7671dc80601771d66f5dc6f59c7059c705c586619715bd715c57599c7159c761c57720299637996375bdbd3bdbd671c1671c167d9f685a190e0380e3872dbd6f9be6bd9c6759d7a9dc775dd73dc5719c680e0f83e037d9f68f1bd8599c8599c805dc805dc865c5865c56256d3dd8980e7880e79⟩,
⟨35,8,[w 5,w 25,w 1,w 4,w 0,w 3,w 2],hints 0x3e1bd8ddbd5be3c7d9f63da3c8ddfd5bdbd7d9bd9f19c8499c9f2167d9f69f216849fb9f19c7d99c9f19c6f59c9f1c18f1c19f1c16f5a79f19c8f19c5b9dc7d9dc5ba0184a015ba017da015b9dc849dc5ba01759d65b9dc6f5bd5b9dc759dc5ba016f5bd9f2016719c9f1dc705c19f1dc6719c9f201705c15b9c5825c5626197d9f65ba1982609625c57d9c55ba196f5bd625c5759c55b9c56f5c562619759d69f27c6719c9f1c5761c59f1c56719c9f27c761d85b9c55b9c56256e771dc5b96e5ba025b96d82609625867d9f65b8f4826096256d7d9f65b96f99e676256e6f5bd5b8f299e676256e6f5bd9f27c6719c9f18c705c19f18c6719c9f27c705c15bac25b99f9e18b7719f626a65b9a19e18b715a19e2787d9f69e20384a039e2037da039e16e84a139e20372dcb9e16e6f5bd9e27872dbe9e2036f5be9e2036bdaf9e22b6719c9e22b6bd9d9e2036719d9e2787a9ea9e203771dc9e2037a9dd9e16e771dd9e20373dcf9e20f715c59e20f73dc69e203715c69e20362e039e20f9e20f9e20f62e0f9e2039e203⟩,
⟨35,7,[w 80,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f66f5bd8de3c7f59c705c16719c85a166719c705c167188771dc5b9dc8060177201771dc8059c7059c705a18ca32685a18ca32685a18f2506859c685a17699e685dca9a0380ea790e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a25b9865b98893237932379423c9423c7059c7059c67d9f715a1a9203a8603⟩,
⟨35,7,[w 35,w 80,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x90a376f59c85a166719c705a7671dc80601771d66f5dc6f59c7059c705a18ca32685a1759bd6859c685a17699e685dc90e0380e3872dbd6f9be6bd9c6759d7a9dc775dd6c9a1689a293237932376f5d66f5d67059c7059c67d9f715a1b5a03b4e037d9f68f1bd8599c8599c805dc805dc8c9a18c9a180ea680ea76216d5b988⟩,
⟨35,8,[w 80,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x3edbd8ddbd5be3c7d9f63ea3c8ddfd5bdbd7d9bdaa99c8499caaa167d9f6aaa16849fbaa99c7d99caa99c6f59caa9c18f1c1aa9c16f5a7aa99c8f19c621dc7d9dc5ba0184a01622017da015b9dc849dc62201759d65b9dc6f5bd621dc759dc5ba016f5bdaaa016719caa9dc705c1aa9dc6719caaa01705c1635a1825a1636327d9f663632825f8635a17d9a1635a16f5a163571759d66358d6f5bd635a1759a1aaaaa6719caa9a1761a1aa9a1671a1aaaaa761da6358d6359e635a1635a16356e771dca9aa67d9f6a9a0384a03a9a037da03a996e84a13a9a0372dcba996e6f5bda9aa672dbea9a036f5bea9a036bdafa9a2b6719ca9a2b6bd9da9a036719da9aa67a9eaa9a03771dca9a037a9dda996e771dda9a036c9b2a9a0f685a1a9a0f6c9a2a9a03685a25b96d84a12621867d9f65b96e84a126216d7d9f65b96e6f5bd62171759d65b96e6f5bd6216f759d6aaaaa705c1aa98c6719caa98c705c1aaaaa6719c6368f6359fa998b7719f636785b9c5a998b685a1a9aa65b98ea998b80e03a998ba998ba9aa680e03⟩,
⟨35,5,[w 284,w 1,w 32,w 0,w 3,w 2],hints 0x75df67f5d7675f67ed9d675c46d19d682047d9a0681be775a0675a068218689f67e1a2689c08fda2675a2689db681a2689dd84e0380dd78f5d780d9d85d9dc35a080da080da283da2⟩,
⟨35,5,[w 64,w 148,w 1,w 0,w 3,w 2],hints 0x75a13901d6672188619c671c36919c6861a869a1685bf905a1671a1685da8120480e13791d675dd76bd9c6759d6c9a1689a27d9a0681be775a0671a068218685a0685dd681b0c35a0⟩,
⟨35,6,[w 148,w 1,w 32,w 0,w 3,w 2],hints 0x75a3875a3d7d9f68f6387f5d67d9d667213672177d9f685e137ed9c7d99c671d6671c38f5c370dd66919c8f59c681f6680fe84e13621f67d9a084da0681d6681dd8f5be775d6775a08f5a06219c671a085da06819c6817185e18686096861a7d9f686a097e1a17d9a1686526856f759bfbae528fda1759a1bad9c671a1761a16859c68571761da869a0681a1775a1685a06861a775dd3f5f67da0384e0380df680f2584e1380de479325759d65bde475e03759d780daf6be2b6719c8adaf676036719de0f256c203681a080db26ca0f685a183db268a03685a2⟩
]
def nb8 : Array Node := #[
⟨35,6,[w 5,w 1,w 282,w 32,w 0,w 3,w 2],hints 0x1d684a3c7599c85a166719c70da46719f84a3a67dbd7719f6719f67e167d9f6949d6949d68c59c8c59c8059f68619865a1685bf8f9a1671a1685da67da1685dc686328c9a187e0380e13791d675dd76bd9c6759d6c19f681a0c360380f256c9a1689a2⟩,
⟨35,6,[w 64,w 5,w 1,w 32,w 0,w 3,w 2],hints 0x1d684a3c7599c85a166719c70da4671f38061275a3c75a01672166720168619865a1685bf8f9a1671a1685da835a16860287e0380e13791d675dd76bd9c6759d8060380cfe6c9a1689a27d9f675a3c75a3c672166721667d9f6861968619c9603c3603⟩,
⟨35,7,[w 5,w 1,w 32,w 0,w 3,w 2],hints 0x5bdd68ddd65be3c7d9f65be3c8ddfd5bdd67d9d6c359c8499ccba167d9f6c3616849fbcb99c7d99cc359c7599ccb9c38f1c3c35c3759a4cb99c8f19c6219f7d99f4060184a01622017da014019f8499fa5d9f7599f5b9dc8f1bda5ddc759dca5d9f8f19fcba016719cc359f8599fc359f6719fcba0185a01a5da1825a1a5e197d9f6a5e19825f8a5da17d9a1a5da1949a1a5d6f759bfa5e9794a3ec91a1759a1cbb2e6719ca5da1761a1a5da1671a1cbb2e761daa5e1967d9fa5da1771a1a5da167da1a5e19771dcc37247d9f6c920384a03c36037da03c90dd84a13c3603791e4c916f759d6c3724791d7c9203759d7cba036bdafc922b6719cc362b6bd9dc92036719dc37246c1b0c920367d9fc36036c1a0c90ff67da0a5e036c9b2c920f685a1a5e0f6c9a2c9203685a2⟩,
⟨35,6,[w 64,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x75a128f1d6672168599c671c169d9c7ce018061275a3c75a01671c1671c368619865a1685d68f9a1671a1685da835a16860287e0380e13791d675dd76bd9c6759d8060380ca86c9a1689a27d9f66f5bd75a3c672166721667d9fcae01685c56861963a0362e03⟩,
⟨35,7,[w 5,w 1,w 4,w 32,w 0,w 3,w 2],hints 0x75a3775a3c7d9f68f2377f5d67d9d667212672167d9f685a127ed9c7d99c671d6671c18f1c1705d669d9c8f19c621f67d90384a12621f67d96d84a12dddd66f6b08f1bda59d675af68f23ccb99c6718c85a166319c6732e85a16621f67d96e84a12621f67d96e84a12621d67596e8f23ca5dd67596e8f23ccb99c6730d705c1c359c6732e705c3622f967e9762d9f68609686197d9f6866097e1a17d9a1686676856f759d6a5e678f9a1759a1cb99c671a1761a16859c6872e761da866c2715a1e29a16868f68619baa1986697865a1a5da16869768619a5e19c91f67da0384a0380df680d6e84a1380de47916e759d6c91e475e03759d780daf6be2b6719c8adaf676036719dc918b62e03c920380d8b80d88c918ec930dc9203c920380f0d80d88c90a980db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 266,w 5,w 1,w 0,w 3,w 2],hints 0x5bdbd8ddbd5be3c7d9f65be3c8ddfd5bdbd7d9bdd759c8499cdc6167d9f6d7616849fbdc59c7d99cd759c6f59cdc5c38f1c3d75c36f5c3dc59c8f19cac9a1825a1aca197d9f6aca19825f8ac9a17d9a1ac9a16f5a1ac9c5759c5ac9c56f5c5da9a1759a1dc7716719cac9a1761a1ac9a1671a1dc771761d8d776a7d9f6daa0384a03d76037da03da96e84a13d760372dcbda96e6f5bdd776a72dbedaa036f5bedc6036bdafdaa2b6719cd762b6bd9ddaa036719daca036c9b2daa0f685a1aca0f6c9a2daa03685a25b99f7d99f5ba0184a015ba017da015b99f8499fac99f7599fac9dc6f5bd5b9dc759dcac99f6f59fdc6016719cd759f70d9fd759f6719fdc60170dc3ac9dc685a1ac99f7159fac99f685a1ac9dc715c5da99f80d9fd75b0da9b0d75b080da0da99f5b9a0⟩,
⟨35,6,[w 280,w 1,w 4,w 0,w 3,w 2,w 59],hints 0x84e136f9be8f1d775e3c831d7675c17059d676168599d675c17059d68201805a068201805a0681dd775a0675a0681c3689c6865a268a19865a2689d78f9a2675a2689d9681a2689dd62e039520380e4d80dd78f5d77319d7099d805a080da080da2815a2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 59],hints 0x61b8d7da4c62df675ad36f63ce5dbd8f2a18f1d6bddd675a4c75a3c5be3c8f24c831d65bdd66718c671c1d1dc17058c7059cd1d9c6731d672169321685b1d8599c9319c671d6671c18f1c1705d67059c8f19c67d8867e015ba01805888059f5b99f67e6567e0193201806658059f9319f67dd667ddc8f1dc771d67719f8f19f8059c6719f7059f67d9c67e01705c3686ce68619e51c58669c865a1bc1a16864c68619a8e198664c865a1a8da1686506856f759d6a8e508f9a1759a1d1d9c671a1761a16859c68747761d88659f67da1771a16859f68619771dcd158b62e03d160380d8b80d06d158ed1654952039320380e5480cde9324d80de47916f759d6d15e475e03759d780daf6be2b6719c8adaf676036719dd15b06c20367d9f80db0680ab67da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 5,w 31,w 1,w 4,w 0,w 3,w 2],hints 0x5bdd68ddd65be3c7d9f65be3c8ddfd5bdd67d9d6a019c8499ca02167d9f6a0216849fba019c7d99ca019c7599ca01c18f1c1a01c1759c1a019c8f19c5cd9f7d99f5ba0184a015ce017da015b99f8499f5bd9f7599f5b9dc8f1dc5bddc759dc5b99f8f19fa02016719ca019f7059fa019f6719fa0201705c3635a1825a1636197d9f663619825f8635a17d9a1635a1635a16356f759d66358d6363ea02806719ca01a1761a1a01a1671a1a0280761d86361967d9f635a1771a1635a167da163619771dc5bd6d9324c625867d9f65bd079324c6256d7d9f6636c6635bd9f58b759bda0280705c1a018c6719ca018c705c1a02806719c5b96e5bd056256f67d9f5bd045bd026256e67d9f636ac5bdc59f58b685a19f67d7d9f69f60384a039f6037da039f4df84a139f603791e49f56f759d69f67d791d79f603759d79f6036bdaf9f62b6719c9f62b6bd9d9f6036719d9f67d6c1b09f60367d9f9f6036c1a09f4ac67da09f6036c9b29f60f685a19f60f6c9a29f603685a29f60362e039f56f9f58e9f67d62d8b9f6039f603⟩,
⟨35,8,[w 76,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5bdd68ddd65be3c7d9f65be3c8ddfd5bdd67d9d6ac59c8499cac6167d9f6ac616849fbac59c7d99cac59c7599cac5c18f1c1ac5c1759c1ac59c8f19c5cd9f7d99f5ba0184a015ce017da015b99f8499f5bd9f7599f5b9dc8f1dc5bddc759dc5b99f8f19fac6016719cac59f7059fac59f6719fac601705c3635c5825c5635717d9f66358d82609635c57d9c56358d635bb635c5635c56356f759d6ac6b16719cac5c5761c5ac5c56719cac6b1761da635c567d9f63571771dc6358d67d9f635c5771c5ab2ac7d9f6ab20384a03ab2037da03ab0e084a13ab203791e4ab16f759d6ab2ac791d7ab203759d7ab2036bdafab22b6719cab22b6bd9dab2036719dab2ac6c1b0ab20367d9fab2036c1a0ab0ad67da0ab20373dcfab20f715c5ab20f73dc6ab203715c65bd6d82609625867d9f65bd6f826096256d7d9f663693635bdab18b759bdac6b16719cac58c705c1ac58c6719cac6b1705c15b96e67d9f62571771dc5bd6f67d9f6256e771dc6367d5bda1ab18b715a1ab2ac83e0fab18b80e03ab18b83e0fab2ac80e03⟩,
⟨35,6,[w 281,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x6f5f68f1bd671f67ed9c671c17059c7720d7d9dc751bd771bd671c1671c3685f67e1a1685c5715a1671a1685da715a1685c57da0380e3872dbd6f9be6bd9c6759d7a9dc775dd6c9a1689a27da127da37759bd671c1671c167d9f835dc685c5685c580d8b80d8e⟩,
⟨35,7,[w 5,w 1,w 4,w 279,w 0,w 3,w 2],hints 0x6f6376f63c7d9f68f2377f5bd7d9bd67227672167d9f685a277ed9c7d99c671bd671c18f1c1705bd69d9c8f19cdedf67dab88de12a75f67dafa8de37621d67590a6f5bd621d67596f6f5bdcbd9c6718c705c16319c6732f705c1621f67da0d8de0d835f67d96d8de37835d67596e6f5bd621d675a0d6f5bd8359c6730e705c1c399c6720d705c1622fd67e0d62d9f68609686327d9f68ca097e1a17d9a1685bd685c5759c5715bd715a1759a1cbd9c671a1761a16859c6872f761da716c2715a1e4da16868f685c5bb5c57160d715a1a79a16860d685c5a79c5c99f67da038de0380df680d6d8de3880dcb72d6d6f5bdc99cb6fa036f5be80daf6be2b6719c8adaf676036719dc998b62e03c9a0380d8b80d88c998ec9a0d83603c9a0380e0d80d88c996d80db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 302,w 2],hints 0xdf237826bd7d9f6a86378defb7d9f65b6378de507d9f6942378316d7d9f6626fe6f65062dbd67227672167d9f685a277ed9c7d99c6718c671c1ce9c17058c7059cce99c67315671c1941c1707157059c9419c67df667e018de01805f68059f8dd9f67d8867ddc5b9dc771887719f5b99f67e6767ddc941dc772677719f9419f8059c6719f7059f67d9c67e01705c36864c6869a7d9f6a8e4c7e1a17d9a1686c6685c5e51c571693715a1bc1a168650685c5a8dc571650715a1a8da1ce99c671a1761a16859c6873a761da7159f67da1771a16859f685c5771c5cddf67da038de0380df680d6d8de3880d8b80e0fcde0f83d8b83e03cde0380e5780d6d94250cde57946039420380daf6be2b6719c8adaf676036719dcddb06c20367d9f80db06816d67da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 5,w 33,w 1,w 4,w 0,w 3,w 2],hints 0x5b5bd8ddbd5b63c7d9f65b63c8ddfd5b5bd7d9bda219c89d9ca22167d9f6a221689dfba219c7d99ca219c6f59ca21c18f1c1a21c16f5a7a219c8f19c5b59f7d99f5b6018de015b6017da015b59f8dd9f5bd9f7599f5b9dc6f5bd5cddc759dc5b99f6f59fa22016719ca219f7059fa219f6719fa2201705c3635a1635a1635867d9f66358d635f8635a16f5a1635c5759c5635c56f5c5635a1759a1a22886719ca21a1761a1a21a1671a1a2288761da635c567d9f635a1771a1635a167da1635c5771c5636ce63609a158b7d9f65b56f942506256d6f5bd5b50c942506256d6f5bda228885a16a218c6719ca218c85a16a22886719c5b56e8360d6256d67d9f5b50b8360d6256d67d9f636b661a19a158b685a1a16857d9f6a16038de03a16037da03a156d8de38a160372dcba156d6f5bda168572dbea16036f5bea16036bdafa162b6719ca162b6bd9da16036719da16856c1b0a160367d9fa16036c1a0a156d67da0a16036c9b2a160f685a1a160f6c9a2a1603685a2a160362e03a160fa160fa160f62e0fa1603a1603⟩,
⟨35,6,[w 278,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x909f68f1f6671f67ed9c671c17059c67e077d99f67ddc7719f6719f67dc3685f67e1a1685c5715a1671a1685da67da1685c57da0380e3880e3c8f6036bd9c6759d6c19f681a06c9a1689a27da377da126f5bd671c1671c167ddc67ddc685c5685c580d8b80d8e⟩,
⟨35,7,[w 5,w 1,w 4,w 277,w 0,w 3,w 2],hints 0x6f6376f63c7d9f68f2377f5bd7d9bd67227672167d9f685a277ed9c7d99c671bd671c18f1c1705bd69d9c8f19cb3df67db8f8de37d25f67da878de12621bd6f50e8f23c621bd6f56f8f23ccc59c6718c85a166319c6733185a1667df667d6e8de07621f67d99f8dd9f67dd667d6e6f5bd621d67599f6f59fcc59c6719f7059f67d9c67f31705c361b937719f62d9f68609686197d9f6866097e1a17d9a1685bd68571759d6b41bd6f5a1759a1cc59c671a1761a16859c68731761da866c2715a1bf5a16868f68619da2198659f67da1b41a16859f68619b4219ca5f67da038de0380df680d6e8de3880dcb72d6e6f5bdca5cb6fa036f5be80daf6be2b6719c8adaf676036719dca58b62e03ca60380d8b80d88ca58eca5b06c20367d9f80db06818867da080db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 276,w 1,w 4,w 0,w 3,w 42,w 2],hints 0x8e1f684df66f9f68e1be759be675f67ed9d8599d67616675c26d99d68201805a0805a068201681be775a0675a0681c4719f6865c6685a171a196f9c671a19675c6675db681dd681c67da0380e3862e03619be80d9d85d9d805a080da080dc6815c6⟩,
⟨35,6,[w 5,w 1,w 4,w 0,w 42,w 2,w 11],hints 0x7d9bd6f5d66f58b8de3c7f5fd671c169d9c672168599c8599c6721667dbd7719f67e018059f8059f67e016719f67dc36f5c57158671619865c5685a171619671c5671da67ddc67dc572dbd6f9be90e0380e3880e3c8f6036bd9c6759d6c19f681a073dc5719c6⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 42,w 2],hints 0xb4e378df907d9f6d2a378268b7d9f66f6376f56f7d9f6446378ddbd7d9bd61b94759bd62dbd67227672167d9f685a277ed9c7d99c8598c8599ccf99c6718c67216cfa16671bd671c1cf9c1705bd69d9ccf99c67df667e018de01805f68059f8dd9f805888059f5b99f67d8867e015ba0167d6f67ddc6f5bd771727719f6f59f8059c6719f7059f67d9c67e01705c37164c716197d9f68664c865c57d9c5866c6685c5bf9a17169371619da619865bd6f5c5b55c5715bd71619b5619cf99c671c5761c57159c6733e761da7159f67e32771dc8c99f67dc5771c5cf1f67da038de0380df680ce18de3880d8b80d10cf18ecf18b62e03cf20380dcb72d6f6f5bdcf1cb6fa036f5be80daf6be2b6719c8adaf676036719dcf1b06c20367d9f80db0680af67da080dcf73e0f715c583dcf71a03715c6⟩,
⟨35,7,[w 40,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f66f5bd8de3c7f59c705c16719c85a166719c705c16719f771dc67d9f8060167d9f771dc67d9c67d9f70d8d8661961a4b866378663c8fa19671d8671d867ddc67ddcada0380eb790e0380e3880e3c8f6036bd9c6759d6c19f681a080e0f81603d4394d2b8d932375be3c4463c671d8671d867ddc67ddc685a1a9203a8603⟩,
⟨35,8,[w 40,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5b5bd8ddbd5be3c7d9f644e3c8ddfd5b5bd7d9bdae59c89d9cae6167d9f6ae61689dfbae59c7d99cae59c6f59cae5c18f1c1ae5c16f5a7ae59c8f19c5b59f7d99f5ba018de015ca017da015b59f8dd9f5bd9f7599f5b9dc6f5bd5c9dc759dc5b99f6f59fae6016719cae59f7059fae59f6719fae601705c36358d636086361963619635867d9f6636196f5bd63571759d66358d6f5bd63619759d6ae6b96719cae619761d8ae6196719cae6b9761d86361967d9f63632771dc6363267d9f63619771dcadab67d9f6ada038de03ada037da03ad8e28de38ada0372dcbad8c46f5bdadab672dbeada036f5beada036bdafada2b6719cada2b6bd9dada036719dadab66c1b0ada0367d9fada036c1a0ad8b067da0ada0388e03ada0f8660fada0f88e05ada03866036369c63609ad98b7d9f66196f6f5bd61986759d6619126f5bd61986759d6ae6b96719cae58c761d8ae58c6719cae6b9761d86196e67d9f61986771dc6190f67d9f61986771dc63685619a1ad98b865a1adab66198ead98b80e03ad98bad98badab680e03⟩,
⟨35,7,[w 275,w 5,w 4,w 0,w 3,w 2],hints 0x5bdbd8ddbd5be3c7d9f65be3c8ddff5bdbd7d9bdd6d9c8499cdae167d9f6d6e16849fbdad9c7d99cd6d9c6f59cdadc18f1c1d6dc16f5c1dad9c8f19c5b99f7d99f5ba0184a015ba017da015b99f8499f5b99f7599f5b9dc6f5bd5b9dc759dcd999f6f59fdae016719cd6d9f7059fd6d9f6719fdae01705c1d6f667d9f6d9a0384a03d6e037da03d996e84a13d6e0372dcbd996e6f5bdd6f6672dbed9a036f5bedae036bdafd9a2b6719cd6e2b6bd9dd9a036719dd6f666c1b0d9a0367d9fd6e036c1a0d996e67da05b9a1825a1626197d9f65ba19825f8625a17d9a15b9a16f5a1625c5759c5a05c56f5c5625a1759a1daf6b6719cd6da1769a1d6da1671a1daf6b769da5b9c567d9f625a1771a1a05a167da1625c5771c5d99a183da1d6db280db2d6db283da2d99a180da2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 274],hints 0x5bb8e7da5b62df66f6d36f63ce61d68f2a18f1bdbe1bd6f65b6f63c5be3c8f25b7f5bd5bdbd6718c671d8d21d87618c7619cd219c6731f6721696e1685b1f8599c96d9c671bd671c18f1c1705bd7059c8f19c67ecf67e01e55dc8069d8059fbd59f67e5b67e015ba018065b8059f5b99f67e5e67d6e6f5bd5be5e9019f6f59f8059c6719f7059f67d9c67e01705c16858d6861961a198658d865a1619a1686656861996e1986665865a196da1685bd685c58f1c5715bd715a18f1a1d219c671a1761a16859c68748761da7159f67da1805a16859f685c5805c5d198b62e03d1a0380d8b80d6ed198ed1a609820396e0380e6080d6e96e5c80dcb72d6e6f5bdd19cb6fa036f5be80daf6be2b6719c8adaf676036719dd19b06c20367d9f80db06816e67da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 5,w 1,w 273,w 4,w 0,w 3,w 2],hints 0x5bdbd8ddbd5be3c7d9f65be3c8de3c5bdbd7d9bda119c8499ca12167d9f6a1216849fba119c7d99ca119c6f59ca11c18f1c1a11c16f5c1a119c8f19c5b99f7d99f5ba0184a015ba017da015b99f8499f5b99f5b99f5b96e6f5bd5b96f5ba40a12016719ca119f7059fa119f6719fa1201705c15b96d96e5b5b96e7d9f65b91696e5b5b96d7d9f65bac85b9d69fd8b6f5bda1284761d8a118c6719ca118c761d8a12846719c5bab05b9dc9fd8b67d9fa05a1825a15ba197d9f6a0619825f85b9a17d9a1a05a16f5a15b9c58f1c5a05c56f5c55b9a18f1a1a12846719ca11a1761a1a11a1671a1a1284761daa05c567d9f5b9a1805a1a05a167da15b9c5805c5a05a1635a15b96e5b915a056e6358d5b9a15b9a19fe7f7d9f69fe0384a039fe037da039fd6e84a139fe0372dcb9fd6e6f5bd9fe7f72dbe9fe036f5be9fe036bdaf9fe2b6719c9fe2b6bd9d9fe036719d9fe7f6c1b09fe0367d9f9fe036c1a09fd6e67da09fe0362e039fd6e9fd8e9fe7f62d8b9fe039fe039fe036c9b29fe0f685a19fe0f6c9a29fe03685a2⟩,
⟨35,5,[w 26,w 105,w 1,w 4,w 0,w 3],hints 0x675c26d99d75ddd77604675c2675c4689c6719a2675a2689db719a2689c680dd78f5d780d9d85d9d84ddd80ddd80da283da26f9be75df6675fb675f6681a077604689f8689f68e203⟩,
⟨35,6,[w 105,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x1f6461f65b5d77d9fd75dbe6f99d7d9fb676176759d85d9d709b6675dd90df6775a0681d777640675c2675c4689f67e1a2869a268a1a689c6719a2675a2689db719a2689c684e03a5a0380d8b80dd7979d780d9d85d9da59dd80ddd80da283da2⟩,
⟨35,6,[w 26,w 56,w 1,w 4,w 0,w 3,w 2],hints 0x75a138f5d66721785d9c671c169d9c77213621dc759dc77240671c1671c36861a869a1685c5715a1671a1685da715a1685c54620380e13791d675dd76bd9c6759d7a9dc775dd6c9a1689a27d9f66f9be75a3d6721767217681a0773026861a6861abf203a5a03⟩,
⟨35,7,[w 56,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x1887d9f646a1384d887d9f65b61384dd68ddd6979f67da5e8ddfd759f675988acdbe75a966f99c84d9c85df67da1784dfb671f667217a4617672ec6719ca459c85eec85d9c7599c7065e705c1759a76725e671dc7d9dc5ba1384d887d9f67721377188b29a07729668188759d6771887716e62240bb19c671dc705c17719c672ec705c3686096861a7d9f686a097e1a17d9a186aeb869a1621a1686eb6861a5ba1a68667685c5759c571667715a1759a1bb19c671a1761a16859c686ec761da716eb715a1771a1686eb685c5771c5465f67da0384e0380df680e9884e13a5a9662e03a5a0380de479298759d6a59e475e03759d780daf6be2b6719c8adaf676036719da59ea7aa03771dc80dea77696771dd80db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 5,w 1,w 0,w 3,w 17,w 2,w 14],hints 0x62302849f6771dc621dc67e016219f805dc7718862327621f67da0162201805f68056d6216d621dc771d6621d6759dc771885bd6f75a3a75a407d9f69023a7f5d67d9d6623116f5d6805bd705dc7059cc219c671dc671c1c21c367227672167d9f685a277ed9c7d99c85a2a8599c8059c6722a6721680601671d6671c1901c1705d669d9c9019c71697715a1771a168697685c5771c568609686197d9f6866097e1a17d9a18660d835a1805a16860d686198060268652685c5759c571652715a1759a1c659c671a1761a16859c68719761dac41ea7aa03771dc80dea77588771ddc41f67da038ea0380df680d728ea3bc420180603c420380e0180d88c429f80de479172759d6c41e475e03759d780daf6be2b6719c8adaf676036719d80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 5,w 1,w 0,w 3,w 183,w 17,w 2],hints 0x67e128dd9f771f68dddc8059f75a127f1d67519f77240771d6672168599c67d9c67e16671c37059c671c169d9c68619865a167da168619685c5715a1685c5715a1671a1685da87e0380e136c19f681a0775dd7a9dc791d675dd76bd9c6759d6c9a1689a2⟩,
⟨35,7,[w 37,w 5,w 1,w 0,w 3,w 17,w 2],hints 0x5b6377ce0184a01806378056d84a1275a3775a4084a12902377f1d6849d65bb596f5d6805bd67212672168de1685a128599c8dd9c85a2a8599c8059c6722a6721680601671d6671c1901c1705d669d9c9019c68612686198de1986612865a18dda18660d835a1805a16860d686198060268652685c5759c571652715a1759a1c299c671a1761a16859c6870a761dac0a1f87e0384a0380e1f80d6e84a13c0a0180603c0a0380e0180d6ec0abb80de47916e759d6c09e475e03759d780daf6be2b6719c8adaf676036719d80db26ca0f685a183db268a03685a2c41887d9dc849dc4756e67ddc8059f5bdd6759dc901dc771d67716e90240c299c671dc705c17719c6730a705c3771a168697715c5a5da1685dc715c57716e771ea80dea7ab02775dc80ddd⟩,
⟨35,6,[w 26,w 5,w 1,w 4,w 0,w 3,w 11],hints 0x759d6671c17059c671c17059c7cddc77212805dc77201671c1671c3685c5715a1685c5715a1671a1685da715a1685c587e0380e1380e3c8f6036bd9c6759d7a9dc775dd6c9a1689a262e127d9f67f5fd8de3c672166721667d9f7720168619686198e20390e03⟩
]
def nb9 : Array Node := #[
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 17,w 2,w 11],hints 0x7d9f6df795d2f398dd1f8dd6d759d68de5e7f63c8f19c705c16719c85a16672166719c8599c705c167188771dc5b9dc8de3a7719f67e5e77240671c1671c3685c5715a168619865a1865a168619685c5715a1671a1685da715a1685c5a5a0380e9890e0380e38a860380ea480e5ec86036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,6,[w 26,w 35,w 5,w 1,w 4,w 0,w 3],hints 0x671c169d9c759dc77201671c1671c3685c5715a1671a1685da715a1685c5791d675dd76bd9c6759d7a9dc775dd6c9a1689a28f1d68599c8599c805dc805dc865a1865a180e1f80e136f5bd75a42672166721667d9f7720168619686198e20390e037d9f6⟩,
⟨35,7,[w 35,w 5,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x8dd218dd6d96637759bd6f59c85a16672166719c8599c705a7671dc8de3a7719f67dd67716f671c1671c368619865a1865a168619685c5715a1671a1685da715a1685c590e0380e38b4e0380ed6791d675dd76bd9c6759d7a9dc775dd6c9a1689a27d9f6cf77dd2eff979d68599c8599c5b9dc621dc865a1865a180e9680e98⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 260,w 17,w 2],hints 0x62212621f67db9162dd684a5e759bd6f5d697a5e7599c85a16672166719c8599c8c6316719c705a7671dc849887719f67ddcc0988771d677240671c1671c368619865a1865a168619686328c9a1685c5715a1671a1685da715a1685c587e0380e13bf20380d6da5a0380e98791d675dd76bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,5,[w 161,w 5,w 4,w 46,w 3,w 2],hints 0x759f87fdd6671f86ad9c671c76959c77202809dc759dc7720268da3671c37e20380e39791d675dd76bd9c6759d7a9dc775dd685f8865a1685c5715a1769a1715a1685c5689a26c9a1⟩,
⟨35,6,[w 5,w 1,w 4,w 46,w 3,w 2],hints 0x75a3775a3c7d9f68f2377f5d67d9d667227672167d9f685a277ed9c7d99c671d6671c18f1c1705d669d9c8f19c771f6772018de01805f6805dc8dddc805d6759dc8f1dc771d6772018f2018059c67ddc7059f7719c67201705c368609686197d9f6866097e1a17d9a168650685c5759c571650715a1759a14919c671a1761a16859c68573761da7160d715a1771a16860d685c5771c55edf67da038de0380df680d728de3880de479172759d65ede475e03759d780daf6be2b6719c8adaf676036719d621ea7aa03771dc80dea77588771dd80db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 86],hints 0x62391849f662df6623886f5d662dbd75a3775a3c7d9f68f2377f5d67d9d6d318c6319cd319c6718c67188d312567227672167d9f685a277ed9c7d99c671d6671c18f1c1705d669d9c8f19c6238567ddc62d9f771f6772018de01805f6805dc8dddc805d6759dc8f1dc771d6772018f2018059c671dc705c17719c67201705c36218d635a1619a16858d685886198668609686197d9f6866097e1a17d9a168650685c5759c571650715a1759a1d319c671a1761a16859c6874c761da7160d715a1771a16860d685c5771c5d2d8b62e03d2e0380d8b80d88d2d8ed2df67da038de0380df680d728de3880de479172759d6d2de475e03759d780daf6be2b6719c8adaf676036719dd2dea7aa03771dc80dea77588771dd80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 26,w 179,w 1,w 4,w 0,w 3,w 2],hints 0x75e128f1d7676168599d675c26d99d77601805dd75ddd77601675c2675c468a19865a2689c6719a2675a2689db719a2689c687e0380e1380dd78f5d780d9d85d9d805dd80ddd80da2815a28e2126f5bd75e3c676166761667d9f7760168a1968a1962e03⟩,
⟨35,7,[w 26,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x7592175a3c84a128f11f8f1d6849d66721267216e4a1685a128599ce499c671d6671c18f1c1705d669d9c8f19c771887720184a0180588805dc849dc805d6759dc8f1dc771d6772018f2018059c671dc705c17719c67201705c368612686195ca1986612865a15cda168650685c5759c571650715a1759a1e499c671a1761a16859c68792761da7160d715a1771a16860d685c5771c5e461f87e0384a0380e1f80ce484a1380de4790c5759d6e45e475e03759d780daf6be2b6719c8adaf676036719de45ea7aa03771dc80dea774b1771dd80db26ca0f685a183db268a03685a2d2d887d98b849f6a2dd66f7958f1bdcf5d675abd8f23ce499c6718c85a166319c6739285a16a1ddc67f988059fca9dc772b880601619a16858d86619635a16858686619e45276398b80e0362f9162f9180e03⟩,
⟨35,7,[w 26,w 5,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x62188849d684a5e75a3c7599c85a16672166719c8599c705a7671dc8498877201771d677240671c1671c368619865a1865a168619685c5715a1671a1685da715a1685c587e0380e13e460380d1a791d675dd76bd9c6759d7a9dc775dd6c9a1689a27d9f6bf18b75a5e75a5e672166721677188773026861968619a6203a5a03⟩,
⟨35,8,[w 5,w 1,w 4,w 0,w 3,w 17,w 2],hints 0x6216d7d9f64a52884a12621267d9f648d6d84a12489d68ddd65be5e7d9f64825e8ddfd5bdd67d9d65b96eac1bda59d662dbda6d9c8499ca6e167d9f6a6e16849fba6d9c7d99ca6e1663216a6d9ca6d9ca6d9c6319ca6e16a6e16a6d9c7599ca6dc1979c1a6dc1759a7a6d9c9799c621dc7d9dc5b91e84a126211c7d9f65b9dc849dc6216fb219fa59dc62d9f6216f759d65b9dc5b9dc5b96f5ba40a6e9b6719ca6ddc705c1a6ddc6719ca6e9b705c3a5da1825a15ca197d9f6a5e19825f85cda17d9a1a5e1963619621a15c5a1a5da1635a15ce195c619a5da199da15bdc5759c5a5dc599dc55bda1759a1a6e9b6719ca6da1761a1a6da1671a1a6e9b761daa5dc5a5dc5621a1771a1a5da1a5da15b9c5771c5a5a967d9f6a5a0384a03a5a037da03a58e584a13a5a9662d8ba5a03a5a03a5a0362e03a591ba598ea5a03791e4a58c6759d6a5a96791d7a5a03759d7a5a036bdafa5a2b6719ca5a2b6bd9da5a036719da5a967a9eaa5a03771dca5a037a9dda58b2771dda5a036c9b2a5a0f685a1a5a0f6c9a2a5a03685a2⟩,
⟨35,6,[w 5,w 1,w 4,w 0,w 3,w 88,w 11],hints 0x7da127d98b6f5bd8de3c7f5fd671c17059c7059c671c1671c17059c7d9dc7716e67d9f805dc805dc77201671c1671c3685c5715a1715a1685c5685c5715a1671a1685da715a1685c57da0380f4e90e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,6,[w 35,w 5,w 1,w 4,w 0,w 3,w 88],hints 0x6f642759bd7059c671c1671c17059c67d9f805dc751bd771bd671c1671c3715a1685c5685c5715a1671a1685da715a1685c590e0380e3872dbd6f9be6bd9c6759d7a9dc775dd6c9a1689a2849f68f1bd7d99c7ed9c805dc805dc7d9a17e1a180df680f4e⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 88],hints 0x5bb95849f662df66f7886f63caf63c8f34b759bda2dbd6f52c6f63c7d9f68f12b8f1bd7d9bd7058c7059cd3d9c6718c671c1d3dc167227672167d9f685a277ed9c7d99c671bd671c18f1c1705bd7059c8f19c772cf67e01e399f8069d805dcdbddc771f6772015ba01805f6805dc5b9dc8065e751dc6f5bd7725e772016f5bd8059c671dc705c17719c67201705c37158d715a1619a16858d685c5619c568609686197d9f6866097e1a17d9a1685bd685c58f1c5715bd715a18f1a1d3d9c671a1761a16859c6874f761da7160d715a1771a16860d685c5771c5d358b62e03d360380d8b80d6ed358ed35f67da03d360380df680d6ed356e80dcb72d6e6f5bdd35cb6fa036f5be80daf6be2b6719c8adaf676036719dd35ea7aa03771dc80dea7756e771dd80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 5,w 1,w 0,w 3,w 181,w 2,w 14],hints 0x7cd9f7719f8ea01805f66f59f8f19f6f5f6781bd6f5d68f1bd67d9c67dc1671f67ed9c671d87619c671c17059c67da1685c5685f67e1a168602835a1685c5715a1671a1685da6c19f681a07da0380e3b80e9f8060372dbd6f9be6bd9c6759d6c9a1689a2⟩,
⟨35,7,[w 45,w 5,w 1,w 0,w 3,w 2,w 14],hints 0x5bb59849f6771dc6f5dc6f63c5bdd48f1dc771bd5bdbd6f63a6f63c7d9f68f23a781bd7d9bd705dc7059cd699c671dc671c1c6dc367227672167d9f685a277ed9c7d99c671bd671c18f1c1705bd7059c8f19c716b2715a1771a1686b2685c5771c568609686197d9f6866097e1a17d9a1685bd685c58f1c5715bd715a18f1a1c6d9c671a1761a16859c6871b761dac45ea7aa03771dc80dea7756e771ddc45f67da038ea0380df680d6e8ea3b80dcb72d6e6f5bdc45cb6fa036f5be80daf6be2b6719c8adaf676036719d80db26ca0f685a183db268a03685a24b96e67e017719f5b5f67da018ea01805f68056d8ea3ac418875a016f5bd8059c6722a705c18a99c67201705c1805a16860d715c5835a168601715c5c460380e01c46018060380f115ba9f⟩,
⟨35,6,[w 45,w 53,w 5,w 1,w 0,w 3,w 2],hints 0x751f68f1d4671f67ed9c671c17059c685f67e1a1685c5715a1671a1685da7da0380e3878dd4755d56bd9c6759d6c9a1689a2771f68dddc6f5bd771d470d9c7059c715a1715a1775dd7a9dc67df37d99f7599f6719f67dc16859f685c567db0681a08059f⟩,
⟨35,7,[w 45,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f66f5bd8de3c5bd9c705c16719c85a166719c705c167130771dc5b9dc8de3a7725d7723c671c1671c3685c5715a168619865a1685c5715a1671a1685da715a1685c5ac20380eb390e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2d0795d2eff5b6374ae3797a3c671c1671c167d9f685c5685c580ea180ea4⟩,
⟨35,6,[w 45,w 5,w 1,w 133,w 0,w 3,w 2],hints 0x6f5f6781bd671f67ed9c671c17059c772127d9dc751bd771bd671c1671c3685f67e1a1685c5715a1671a1685da715a1685c57da0380e3872dbd6f9be6bd9c6759d7a9dc775dd6c9a1689a27da0180637759bd671c1671c167d9f685c5685c580e0180f2d⟩,
⟨35,7,[w 45,w 35,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x90a376f59c85a166719c705c1671dc8de3a771d4771bd671c1671c368619865a1685c5715a1671a1685da715a1685c590e0380e3872dbd6f9be6bd9c6759d7a9dc775dd6c9a1689a27d9f68f1bd8599c8599c5b9dc4c9dc865a1865a180eb080eb35b6374b237759bd671c1671c167d9f685c5685c580ed380ed6df795e22ff⟩,
⟨35,8,[w 45,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x4cdbd8ddbd5be3c7d9f64c63c8de3c5bdbd7d9bdad59c8499cad6167d9f6ad616849fbad59c7d99cad59c6f59cad5c18f1c1ad5c16f5c1ad59c8f19c5b9dc7d9dc5b96e84a125b92f7d9f65b9dc849dc5b96f5b9d45b9dc5b9dc5b96e6f5bdad6b56719cad5dc705c1ad5dc6719cad6b5705c3ac9a1825a15ba197d9f6aca19825f85b9a17d9a1ac9a16f5a15b9c58f1c5ac9c56f5c55b9a18f1a1ad6b56719cad5a1761a1ad5a1671a1ad6b5761daac9c5ac9c55b9a1771a1ac9a1ac9a15b9c5771c5ac2b07d9f6ac20384a03ac2037da03ac16e84a13ac20372dcbac16e6f5bdac2b072dbeac2036f5beac2036bdafac22b6719cac22b6bd9dac2036719dac2b07a9eaac203771dcac2037a9ddac16e771ddac2036c9b2ac20f685a1ac20f6c9a2ac203685a25b96d7d9f65b96e84a125b92d7d9f65b96d84a125ba965b9d6ac18b6f5bdad6b56719cad58c705c1ad58c6719cad6b5705c15ba7f5b99fac18b7719f5b96e685a1ac98d715c5ac98d685a15b96e715c5ac2b080e03ac18bac18bac18b80e03ac2b05b98e⟩,
⟨35,6,[w 285,w 1,w 4,w 0,w 3,w 2,w 47],hints 0x84e136f9be8f1d775e3c8f1d7675c17059d676168599d675c16d99d68201771a068201805a0681d575da0675a0681c1689c5715a268a19865a2689c5715a2675a2689db681a2689c562e0390e0380e3880dd78f5d77319d7099d805a080da073da2719a2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 47],hints 0x623987da3762df675ad36f63ce39bd8f2a18f1d6de1d675a3775a3c5be3c8f2378f1d65bdd66718c671c1d49c17058c7059cd499c6726b672168de1685a6b8599c8dd9c671d6671c18f1c1705d669d9c8f19c67f8567e01ae2018074b7719fa1d9f67d8867e018de01805888059f8dd9f67dd667d6f8f1d45bdd67599f8f19f8059c6719f7059f67d9c67e01705c16858d685c5619c57158d715a1619a16864c686198de198664c865a18dda168650685c5759c571650715a1759a1d499c671a1761a16859c68752761da7159f67da1805a16859f685c5805c5d458b62e03d460380d8b80d35d458ed464390e038de0380e4380ce78de3880de47916f759d6d45e475e03759d780daf6be2b6719c8adaf676036719dd45b06c20367d9f80db0680b367da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 54,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5bdd68ddd65be5e7d9f65be5e8ddfd5bdd67d9d6b359c8499cb36167d9f6b3616849fbb359c7d99cb359c7599cb35c1979c1b35c1759a7b359c9799c6219f7d99f5ba0184a01622017da015b99f8499f5b96f5b9d46216f759d65b99f5b99fb36016719cb359f7059fb359f6719fb3601705c1b25a1825a15be197d9f6b2619825f85bda17d9a1b25a199da15bdc5759c5b25c599dc55bda1759a1b36cd6719cb35a1761a1b35a1671a1b36cd761dab25c567d9f621a1805a1b25a167da15b9c5805c5b22c87d9f6b220384a03b22037da03b20e884a13b2203791e4b216f759d6b22c8791d7b2203759d7b22036bdafb222b6719cb222b6bd9db22036719db22c86c1b0b220367d9fb22036c1a0b20b467da0b22036c9b2b220f685a1b220f6c9a2b2203685a25bd6d8de376216f7d9f65bd368de376216d7d9f65ba7f5b9bdb218b759bdb36cd705c1b358c6719cb358c705c1b36cd6719c622965bddcb218b67d9f5bd6f715c5b258d685a1b258d715c56216f685a1b22c85bd8eb218b80e03b218bb218bb22c880e03⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 283,w 2],hints 0xdf6377dabd849f6a86378defc84a125b6378de5e84a1297a377f56d849fd5b6ff6f65e62dbd67212672168de1685a128599c8dd9c6718c671c1cedc17058c7059cced9c67277671c1979c1706777059c9799c67e5b67d6d84a125b65b8e99f8499f67ec867ddce55dc772967719fbd59f67e5e67ddc5b9dc7725e7719f5b99fced9c6719f7059f67d9c67f3b705c368612686198de1986612865a18dda16858d685c5625c57158d715a1625a168667685c5979c571667715a1979a1ced9c671a1761a16859c6873b761da7159f67da1771a16859f685c5771c5ce61f87e0384a0380e1f80d6d84a13ce58b62e03ce60380d8b80d6dce58e80f1680d6d97a5ece716ce60397a0380daf6be2b6719c8adaf676036719dce5b06c20367d9f80db06816d67da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 5,w 1,w 248,w 4,w 0,w 3,w 2],hints 0x5b5bd8ddbd5b63c84a125b63c8de3c5b5bd849bda299c8499ca2a168de16a2a1684a16a299c8dd9ca299c6f59ca29c18f1c1a29c16f5a7a299c8f19c5b59f5b59f5b56d84a125b56d5ba3a5b99f7599f5b9dc6f5bd5b9dc759dc5b99f6f59fa2a8a6719ca299f7059fa299f6719fa2a8a705c35b6cf5b5f6a1d8b849f65b56f97a5e5b56d6f5bd5b53897a5e5b56d6f5bda2a8a8c631a298c6719ca298c8c631a2a8a6719c5b6b85b601a1d8b67d9fa25a1849a15b6198de19a261984a195b5a18dda1a25a16f5a15b9c5759c5a25c56f5c55b9a1759a1a2a8a6719ca29a1761a1a29a1671a1a2a8a761daa25c567d9f5b9a1771a1a25a167da15b9c5771c5a25a1635a15b6325ba32a2632636325b5a15b5a1a1e8787e1fa1e0384a03a1e0387e03a1d6d84a13a1e0372dcba1d6d6f5bda1e8772dbea1e036f5bea1e036bdafa1e2b6719ca1e2b6bd9da1e036719da1e876c1b0a1e0367d9fa1e036c1a0a1d6d67da0a1e8762d8ba1e03a1e03a1e0362e03a1d6da1d8ea1e036c9b2a1e0f685a1a1e0f6c9a2a1e03685a2⟩,
⟨35,5,[w 18,w 1,w 4,w 0,w 120,w 2],hints 0x6fa0380dbe671f67ed9c671af6759d77601805dd755be775be671c2671c4685f67e1a1685b2689a2671a1685db719a1685c675dfd7d9d780dbe75dbe671b6671c2681a075ddd685c6685c6⟩,
⟨35,6,[w 1,w 4,w 0,w 3,w 120,w 2,w 14],hints 0x2137d98b80e03a75f680e03a753a75dd75f1d77d9fd75dbe6f9c26719c7099c7d9fb6719c6bd9d6759c709b6671a0681f68063b80e0180e9d75e3d75e01671c2671c2719a1685c6685f67e1a1685b2689a2685c6719a1671a1685db719a1685c6⟩,
⟨35,6,[w 18,w 74,w 1,w 4,w 0,w 3,w 2],hints 0x6f9f68e1be671f67ed9c671c27099c77601805dd755be775be671c2671c3685f67e1a1685c6719a1671a1685da719a1685c67da0380e3880dbe4e9be6bd9c6759d7a9dd80ddd6c9a1689a27da137da38759be671c2671c2681a0805dd685c6685c680d8b80f88⟩,
⟨35,7,[w 74,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x188aee137da9d7d9be4f1be75988759d6621d66f97c6f9be96dbe8f1f67da3c96dfd6f9f66f9c2a55c2672ef6719ca559c70aef7099c89d9c859f67da1689dfb671f66719c6f99c70a3c709c26f9a76723c67188b45a08069d681887d9f6805888056d6223a805d67596e6f9be621d675a016f9be8059c6722a709c28a99c67201709c271aee719a1621a1686ee685c65b9c668609686197d9f6866097e1a17d9a1685be685c6759c6719be719a1759a1bbd9c671a1761a16859c686ef761da71a0d719a1805a16860d685c6805c6a769d62e03a7603a75f67da0396e0380df680e9d96e5c80de47929f6f9be4ede475e036f9be80daf6be2b6719c8adaf676036719da760180603a7e0380e0180e9da769d80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 18,w 5,w 1,w 4,w 0,w 2,w 11],hints 0x7d9bd671c17059c672168599c751bd771bd77201805dc671c1671c3685c5715a168619865a1671a1685da715a1685c572dbd6f9be90e0380e386bd9c6759d7a9dc775dd6c9a1689a262dbd759bd7f5fd8f237671c1671c167d9f805dc685c5685c580e3d80e3c⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 14,w 11],hints 0xe6395d2f467d9f68de376f5bd4fa3c8f16f96e3c7f59c705c1671c16719c7059c85a166719c705c167188806015b99f67e5b8063a8063c90201671c1671c1685c5715a1715a1685c568619865a1685c5715a1671a1685da715a1685c5a760380e9fa860380ea49820380e5c80e3c8f6036bd9c6759d8060380d6d6c9a1689a2⟩
]
def nb10 : Array Node := #[
⟨35,6,[w 28,w 18,w 5,w 1,w 4,w 0,w 2],hints 0x671f67ed9c77201805dc671c1671c3685f67e1a1671a1685da715a1685c57da0380e426bd9c6759d7a9dc775dd6c9a1689a27da127da42671c1671c167d9f805dc685c5685c580e3d80e3c8ddbd7059c7059c6f5d4771bd715a1715a16f5cb6f9be759bd⟩,
⟨35,7,[w 28,w 5,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x849f65023c8f16f9663c7d9c16719c7059c7d9fb6719c705c16719f67df68056d8063c90201671c1671c1715a1685c5685f67e1a1685c5715a1671a1685da715a1685c5af60380ec07da0380ce980e3c8f6036bd9c6759d8060380d6d6c9a1689a2d3798d2f8e96df66f5bd7059c7059c5ba0162201715a1715a1a7e03a7603⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 81,w 3,w 2,w 14],hints 0x849f66f588621bd7da5b6f78862e5b7da5b7d9d66f5c16719c7059c7d9fb6719c705c16719c761d86719f67df68063a805bd621bd8071162201671c1671c1715a1685c5685f67e1a1685c5715a168573a79a1671a1685da715a1685c5be20380d7c7da0380e5c72dbd6f9be80e9fa76036bd9c6759d8060380cb56c9a1689a2⟩,
⟨35,6,[w 150,w 18,w 1,w 4,w 0,w 3,w 2],hints 0x6f9f68e1be671f67ed9c671c27099c77601805dd755be775be671c2671c4685f67e1a1685c6719a1671a1685db719a1685c67da137da38759be671c2671c2681a0805dd685c6685c67da0380e384e9be6bd9c6759d805dd80ddd6c9a1689a262e03⟩,
⟨35,7,[w 18,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x6f6376f5407d9f64fa378ddbd7d9bd67227672167d9f685a277ed9c7d99c671bd671c1e25c1705bd7059ce259c771f6772018de01805f6805dc8dddc80588751dc6f5bd77188772016f5bd8059c671dc705c17719c67201705c368609686197d9f6866097e1a17d9a1685bd685c55cdc5715bd715a15cda1e259c671a1761a16859c68789761da7160d715a1771a16860d685c5771c5e21f67da038de0380df680cea8de3880dcb72cc76f5bde21cb6fa036f5be80daf6be2b6719c8adaf676036719de21ea7aa03771dc80dea774b8771dd80db26ca0f685a183db268a03685a2a2df67db958de12d35f67dad38de37d2d887598b6f5bde259c6718c705c16319c67389705c19fe0167f7d7719fcb201806b0771dc625a16858d715c5635a168589715c5e220380d8be218b62e0380f8850d8e⟩,
⟨35,7,[w 18,w 5,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x8ddf6621886f5bd7da5b6f5c16719c7059c7d9fb6719c705c1671dc771f68063a805bd621bd671c1671c1715a1685c5685f67e1a1685c5715a1671a1685da715a1685c5e220380d3c7da0380e5c72dbd6f9be6bd9c6759d8060380cb66c9a1689a2be18b7da5b7da5b759bd671c1671c18058880711685c5685c580e9d80e9f⟩,
⟨35,8,[w 5,w 1,w 4,w 0,w 3,w 2,w 14],hints 0x5b96eae212a75f662df6515bd511bd621d65bdd6621d6499d6509bd5bdbd5b5bd96dbd5063c7d9f64fe3c96dfd5b5bd7d9bda81c1631c1a819ca819ca819c6319ca81c1a81c1a819c89d9ca82167d9f6a821689dfba819c7d99ca819c6f59ca81c18f1c1a81c16f5a7a819c8f19c6216db3d9fa760162d9f6216d7d9f65ba015ba015b56d5ba3a62201759d65b92f6f5bd6211c759d65ba016f5bda82016719ca822a705c1a822a6719ca8201705c1a79c5635c5621a1619a1a79a1635a15cdc55c5c5a79a1825a15ca197d9f6a7a19825f85b5a17d9a1a79a16f5a15cdc5759c5a79c56f5c55cda1759a1a82a06719ca81a1761a1a81a1671a1a82a0761daa79c5835c5621a1805a1a79a1835a15b9c5805c5a769d62d8ba7603a7603a760362e03a753da758ea769d7d9f6a760396e03a76037da03a74eb96e5ca760372dcba74c86f5bda769d72dbea76036f5bea76036bdafa762b6719ca762b6bd9da76036719da769d80601a7603a7603a760380603a74b9a74b7a76036c9b2a760f685a1a760f6c9a2a7603685a2⟩,
⟨35,6,[w 5,w 1,w 4,w 0,w 89,w 2,w 11],hints 0x849d66f5bd7598b8de3c7f5fd671c169d9c672168599c8599c67216759dc7716e77201805dc67d9f77201671c1671c3685c5715a168619865a1865a168619671a1685da715a1685c5791d675dd790e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,6,[w 28,w 5,w 1,w 4,w 0,w 89,w 2],hints 0x90a127d9f6672168599c8599c6721677201805dc67d9f77201671c1671c368619865a1865a168619671a1685da715a1685c587e0380e1380e3c8f6036bd9c6759d7a9dc775dd6c9a1689a28ddd66f5bd7059c69d9c771d677201715a1715a1759e475dd7⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 89,w 2],hints 0xb4e378df9184a12d2e377da8b849f675a377594884a1251e378ddd6849d65bb956f5d662dbd67212672168de1685a128599c8dd9c8598c8599cd019c6718c67216d0216671d6671c1d01c1705d669d9cd019c7725b7720184a018065b805dc849dc806c867ddcbfd9f7729677201dc201805d6759dc5b9dc771d6772015ba018059c671dc705c17719c67201705c368612686198de1986612865a18dda18658d865a1625a16858d68619626196873f685c5759c57173f715a1759a1d019c671a1761a16859c68740761da7160d715a1771a16860d685c5771c5cf61f87e0384a0380e1f80d6e84a1380d8b80d6ecf58ecf58b62e03cf60380de47916e759d6cf5e475e03759d780daf6be2b6719c8adaf676036719dcf5ea7aa03771dc80dea7756e771dd80db26ca0f685a183db268a03685a2⟩,
⟨35,6,[w 37,w 53,w 5,w 1,w 0,w 3,w 2],hints 0x759f38f1d6671f37e59c671c169d9c685f37d1a1685c5715a1671a1685da8120480e2e791d675dd76bd9c6759d6c9a1689a284a01805f36f5bd8f1d67059c7059c715a1715a1aee03806037d99f67dd47599f6719f67dc16859f685c567db0681a07719f⟩,
⟨35,7,[w 37,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x84a126f5bd8de3c5b59c705c16719c85a166719c705c16714a806015ba5a806378063c90201671c1671c1685c5715a168619865a1685c5715a1671a1685da715a1685c5ae20380ebb90e0380e3880e3c8f6036bd9c6759d8060380d6d6c9a1689a2d4795d2f8e96e375be3c51e3c671c1671c167d9f685c5685c5a9203a8603⟩,
⟨35,6,[w 37,w 5,w 1,w 157,w 0,w 3,w 2],hints 0x75a127f1d6672168599c671c169d9c7ce01806126f5bd75a01672166720168619865a1685c5715a1671a1685da835a16860287e0380e13791d675dd76bd9c6759d8060380ebb6c9a1689a27d9dc759dc7723c671c1671c367d9f685c5685c5771ea775dd⟩,
⟨35,7,[w 37,w 28,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x90a3c8499c85a166719c705c1671f3806128063c90201671c1671c168619865a1685c5715a1671a1685da715a1685c587e0380e1380e3c8f6036bd9c6759d8060380d6d6c9a1689a28de126f5bd7059c7059c5ba0153201715a1715a1aee03ae2037d9f65be3c5223c671c1671c167d9f685c5685c5b0203af603e6395e478e⟩,
⟨35,8,[w 37,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5b5bd8ddbd5363c84a1252e3c8de3c5b5bd849bdaf19c8499caf2168de16af21684a16af19c8dd9caf19c6f59caf1c18f1c1af1c16f5a7af19c8f19c5b56d5b9f35ba015ba015b56d84a125ba01759d65b96e6f5bd5b91e759d65ba016f5bdaf2016719caf22a705c1af22a6719caf201705c1ae9a1849a15ba198de19aea1984a195b5a18dda1ae9a16f5a15b9c5759c5ae9c56f5c55b9a1759a1af2bc6719caf1a1761a1af1a1671a1af2bc761daae9c5835c55b9a1805a1ae9a1835a15b9c5805c5ae2b887e1fae20384a03ae20387e03ae16e84a13ae20372dcbae16e6f5bdae2b872dbeae2036f5beae2036bdafae22b6719cae22b6bd9dae2036719dae2b880601ae203ae203ae20380603ae16eae0baae2036c9b2ae20f685a1ae20f6c9a2ae203685a25ba9d5b9f6ae18b849f65b96f759d65b96e6f5bd5b949759d65b96e6f5bdaf2bc6719caf18c705c1af18c6719caf2bc705c15b6875b59fae18b8059f5b96e685a1ae98d715c5ae98d685a15b986715c5ae2b85b98eae18b80e03ae18bae18bae2b880e03⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 271,w 2],hints 0xbfe3784abd7d9f6a86378df7f7d9f65b6378de3c7d9f68f2378f16d7d9f66237d6f63c62dbd67227672167d9f685a277ed9c7d99c6718c671c1d09c17058c7059cd099c6726d671c18f1c17066d7059c8f19c67df667d6d8ddf35b5f67d99f8dd9f67f8567ddcac1dc7734b7719f9fd9f67d8867ddc8f1dc771887719f8f19fd099c6719f7059f67d9c67f42705c368609686197d9f6866097e1a17d9a16858d685c5625c57158d715a1625a168650685c58f1c571650715a18f1a1d099c671a1761a16859c68742761da7159f67da1771a16859f685c5771c5d05f67da038de0380df680d6d8de3880d8b80d6dd058ed058b62e03d060380e4780d6d8f23cd06478f6038f20380daf6be2b6719c8adaf676036719dd05b06c20367d9f80db06816d67da080db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 196,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5b5bd96dbd5b63c7d9f65b63c96dfd5b5bd7d9bdb499c89d9cb4a167d9f6b4a1689dfbb499c7d99cb499c6f59cb49c18f1c1b49c16f5a7b499c8f19c5b56d5b9f36216d7d9f65b59f5b59f6219f7599f5b9dc6f5bd621dc759dc5b99f6f59fb4ad26719cb499f7059fb499f6719fb4ad2705c3b41a1825a15b6197d9f6b4219825f85b5a17d9a1b41a16f5a15cdc5759c5b41c56f5c55cda1759a1b4ad26719cb49a1761a1b49a1671a1b4ad2761dab41c567d9f621a1771a1b41a167da15b9c5771c5b3ecf7d9f6b3e0396e03b3e037da03b3d6d96e5cb3e0372dcbb3d6d6f5bdb3ecf72dbeb3e036f5beb3e036bdafb3e2b6719cb3e2b6bd9db3e036719db3ecf6c1b0b3e0367d9fb3e036c1a0b3d6d67da0b3e036c9b2b3e0f685a1b3e0f6c9a2b3e03685a25b6875b612b3d8b7d9f65b56f8f23c6216d6f5bd5b54f8f23c6216d6f5bdb4ad285a16b498c6719cb498c85a16b4ad26719c6229d5b601b3d8b67d9f5b57186619b418d685a1b418d866196216d685a1b3ecf5b58eb3d8b80e03b3d8bb3d8bb3ecf80e03⟩,
⟨35,7,[w 295,w 5,w 4,w 0,w 3,w 2],hints 0x5b5bd8ddbd5b63c7d9f65b63c8ddfdd9dbd7d9bdd719c8499cdb6167d9f6d7216849fbdb59c7d99cd719c6f59cdb5c18f1c1d71c16f5a7db59c8f19c5b59f7d99f5b60184a015b6017da015b59f8499f5bd9f7599f5bddc6f5bd5bddc759dc5bd9f6f59fdb6016719cd719f7059fd719f6719fdb601705c3d73677d9f6d9e0384a03d72037da03d9d6d84a13d720372dcbd9d6d6f5bdd736772dbed9e036f5bedb6036bdafd9e2b6719cd722b6bd9dd9e036719dd73676c1b0d9e0367d9fd72036c1a0d9d6d67da05b5a1825a1b32197d9f6a3619825f8625a17d9a15bda16f5a1625c5759c5a35c56f5c5b31a1759a1db76d6719cd71a1761a1d71a1671a1db76d761da5bdc567d9f625a1771a15bda167da1625c5771c5d9da183da1d71b280db2d71b283da2d9da180da2⟩,
⟨35,7,[w 5,w 1,w 0,w 3,w 158,w 2],hints 0x6219f7d99f5b60184a01622017da015b59f8499f5b5bd8e9bd5b6407d9f65b6408e9fdc9dbd7d9bd5bdbd771bd621d667d9f621d6771dc5bdbd67d9fc3d9c8499ccc2167d9f6c3e16849fbcc19c7d99cc3dc167d9fcc19c8059cc3d9c67d9fcc1c1805c3c3d9c6f59ccc1c1901c1c3dc16f5a7cc19c9019cca1a1825a15b6197d9f6ca219825f85b5a17d9a1ca1c567d9f621a1771a1ca1a167da15bdc5771c5ca1a16f5a15bdc5759c5ca1c56f5c55bda1759a1cc3306719cc3da1761a1ca1a1671a1cc330761dac3f277d9f6c9e0384a03c3e037da03c9d6d84a13c3f276c1b0c9e0367d9fc3e036c1a0c9d6d67da0c3e0372dcbc9d6d6f5bdc3f2772dbec9e036f5becc2036bdafc9e2b6719cc3e2b6bd9dc9e036719dc3e036c9b2c9e0f685a1ca20f6c9a2c9e03685a2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 158,w 2],hints 0xdf5f67dab884a12a75f67dafc84a126f65b6f65e7d9f697a5b7f5bd7d9bd6f6b06f5d6e61d675a96759bdbe1bd67212672167d9f685a127ed9c7d99c7058c7059ccc19c6718c671c1cc1c1671bd671c1979c1705bd69d9c9799c621f67d96d84a12621f67d96d84a126230067f2862d9f621d67596f6f5bd621d67596f6f5bdcc19c6730f705c1c3d9c67330705c168609686197d9f6866097e1a17d9a17158d715a1621a16858d685c5625c5685bd685c5759c5715bd715a1759a1cc19c671a1761a16859c68730761da71728715a1621a168728685c55bdc5c9df67da0384a0380df680d6d84a13c9d8b62e03c9e0380d8b80d88c9d8e80dcb72d6d6f5bdc9dcb6fa036f5be80daf6be2b6719c8adaf676036719dc9f0fc9e03c9e0380f0f80d88c9d6d80db26ca0f685a183db268a03685a2⟩,
⟨35,7,[w 192,w 5,w 1,w 0,w 3,w 2],hints 0x5b5bd8ddbd5b63c7d9f65b63c8ddfddb1bd7d9bdd7d9c8499cdd2167d9f6d7e16849fbdd19c7d99cd7d9c6f59cdd1c18f1c1d7dc16f5a7dd19c8f19cdb9a1825a15b6197d9f6dba19825f85b5a17d9a1db9a16f5a15b9c5759c5db9c56f5c55b9a1759a1dd3746719cd7da1761a1db9a1671a1dd374761dad7f6c7d9f6db20384a03d7e037da03db16d84a13d7e0372dcbdb16d6f5bdd7f6c72dbedb2036f5bedd2036bdafdb22b6719cd7e2b6bd9ddb2036719dd7e036c9b2db20f685a1dba0f6c9a2db203685a25b59f7d99f5b60184a015b6017da015b59f8499f5b99f7599f5b9dc6f5bd5b9dc759dc5b99f6f59fdd2016719cd7d9f7059fd7d9f6719fdd201705c35b9dc685a1db99f7159fdb99f685a15b9dc715c5db19f80d9fd7db0db1b0d7db080da0db19f5b5a0⟩,
⟨35,7,[w 270,w 5,w 1,w 4,w 3,w 2],hints 0x5b5bd8ddbd5b63c7d9f65b63c8ddfddcdbd7d9bd5b59f7d99f5b60184a015b6017da015b59f8499f5bd9f7599f5bddc6f5bd5bddc759dc5bd9f6f59fdd5a1825a15b6197d9f6dd619825f85b5a17d9a1dd5a16f5a15bdc5759c5dd5c56f5c55bda1759a1dd5c567d9f5bda1771a1dd5a167da15bdc5771c5a0f737d9f6dce0384a03a0e037da03dcd6d84a13a0e0372dcbdcd6d6f5bda0f7372dbedce036f5bea0f736c1b0dce0367d9fa0e036c1a0dcd6d67da0a0e036c9b2dce0f685a1dd60f6c9a2dce03685a2a319c8499ca32167d9f6a3216849fb61d9c7d99ca319c6f59ca31c18f1c1a31c16f5a75b59c8f19c5b5c167d9f5b59c8059c5b59c67d9f5b5c1805c35b5d8685a1dd59c5b59cdd59c685a15b5d85b5dadcd9c8ad9ca0daf80dafa0daf8ad9ddcd9c80d9d⟩,
⟨35,8,[w 5,w 1,w 4,w 0,w 269,w 3,w 2],hints 0x5b5bd5b5bd5b56d7d9f65b56d5bdfd5b6d35b637a2d8b7d9f65b6bd5b63ca2d8b6f5bda319c8499ca32167d9f6a3216849fba319c7d99ca319c6f59ca31c1a31c1a31c16f5a7a319ca319ca319c6319ca316da3155a328c6318ca319ca319c5b59f7d99f5b60184a015b6017da015b59f8499f5bd9f7599f5bddc6f5bd5bddc759dc5bd9f6f59f5b59f5b59f5b56d5b9545b56d54d525b59f5b59fa32016719ca319f7059fa319f6719fa3201705c3a35a1825a15b6197d9f6a3619825f85b5a17d9a1a35a16f5a15bdc5759c5a35c56f5c55bda1759a1a35a1635a15b56d5bd51a356d6358d5b5a15b5a1a328c6719ca31a1761a1a31a1671a1a328c761daa35c567d9f5bda1771a1a35a167da15bdc5771c5a2e8b7d9f6a2e0384a03a2e037da03a2d6d84a13a2e0372dcba2d6d6f5bda2e8b72dbea2e036f5bea2e0362e03a2d6da2d8ea2e8b62d8ba2e03a2e03a2e036bdafa2e2b6719ca2e2b6bd9da2e036719da2e8b6c1b0a2e0367d9fa2e036c1a0a2d6d67da0a2e036c9b2a2e0f685a1a2e0f6c9a2a2e03685a2⟩,
⟨35,6,[w 272,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x21384dbe6fa388f5fd675c27099d6761785d9d675c27099d5c9ea7a96e7aa01805ea805ea7aa01675c2675c4689c6719a268a1a869a2689c6719a2675a2689da719a2689c6a860380d8b9720380e3880e3d97a03675c2675c2681a0689c6689c6⟩,
⟨35,7,[w 87,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x16fb02138dea184d6db59be8f2a16f96d8de378f16f8f18a629fd67699675c1bc5c1706997059dbc59d6766b676168de1685a6b8599d8dd9d6766d675c18f1c17066d7059d8f19d68172681dc5b9dc77172771a05b9a06825b682018de018065b805a08dda06825e681dc8f1dc7725e771a08f1a08059d675a0705a06819d68201705c368af2689c55c9c5716f2715a25d9a268a4c68a198de198664c865a28dda268a50689c58f1c571650715a28f1a2bc59d675a2761a26899d68af1761da715a0681a2771a2689a0689c5771c5a86a162e03a8603a864390e038de0380e4380ea18de3880e4780ea48f23ca86478f6038f20380dcc7322b6759d8adcc70a036759d55dea7aa03681a080dea776a4681a080dcf73e0f689a283dcf71a03689a2⟩,
⟨35,7,[w 5,w 268,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f6759d68de3c7f59c705c16719c85a166719c705c16719f771dc67d9f8060167d9f771dc67d9c67d9f70da161aa368637931a16863c941a1671a1685d867da1685dce118b93237932379423c9423c7059c7059c8359f8359f715a1bc20380d7690e0380e3880e3c8f6036bd9c6759d6c19f681a06c9a1689a280e0f83e03⟩,
⟨35,7,[w 223,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f6759d68de3c7f59c705c16719c85a166719c705c16719f771dc67d9f8060167d9f771dc67d9c67d9f70ea37158671619865c5865c571619671c5671da67ddc67dc5e520380d7290e0380e3880e3c8f6036bd9c6759d6c19f681a073dc5719c6d298b5be374463c671c1671c167ddc67ddc685a1a9203a8603⟩,
⟨35,5,[w 5,w 118,w 78,w 0,w 3,w 2],hints 0x90a427f5fd672166a99c671c16919c77201805dc759dc772017619c70d9c686196b5a1685c56a1a168da3685da685dc809a190e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,5,[w 267,w 5,w 1,w 0,w 3,w 2],hints 0x751f37f5d4671f36a99c671c16919c685f37d1a1685c56a1a1671a1685da8120480e2e78dd4755d56bd9c6759d6c9a1689a267e018059f67dbd7719f6719f67dd86859f685dc67db0681a0⟩,
⟨35,5,[w 5,w 1,w 78,w 46,w 3,w 2],hints 0x90a427f5fd67e166a99f67dc16919f77201805dc759dc772017619f70d9f686196b5a1685c56a1a168da3685da685dc809a190e0380e3880e3c8f6036c19f681a07a9dc775dd6c9a1689a2⟩,
⟨35,6,[w 5,w 1,w 78,w 0,w 3,w 2,w 86],hints 0x8499f6f59f8de3c7f5fd67d9c67d5d672166a99c671c16919c5719f77201805dc759dc772017619c70d9c67da16855b686196b5a1685c56a1a1671a1685da685dc809a16c19f681a090e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,7,[w 5,w 1,w 78,w 4,w 0,w 3,w 2,w 11],hints 0x84a126f5bd8de3c7f59c705c16719c85a166719c705c16719f5b95e67e3796d9f67e3c9799f6719f67dc1e158b96e3796e3797a3c97a3c7619c7619c7719f685c5715a168619865a1685c5715a1671a1685da67da1685c5686328c9a1bd60380d6e90e0380e3880e3c8f6036bd9c6759d6c19f681a0a860380ea46c9a1689a2⟩
]
def nb11 : Array Node := #[
⟨35,6,[w 5,w 118,w 4,w 0,w 3,w 2,w 11],hints 0x1f67d9d675a378f1fd671c17059c672168599c671c17059c621dc7715b77201805dc805dc77201671c1671c3685c5715a168619865a1685c5715a1671a1685da67da1685c561a0380d7290e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,6,[w 5,w 1,w 4,w 46,w 3,w 2,w 11],hints 0x1f67d9d675a378f1fd671c17059c672168599c671c17059c621dc7715d77201805dc805dc7720167d9f671c3685c5715a168619865a1685c5715a1671a1685da715a1685c55ee0380d7290e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,7,[w 5,w 1,w 4,w 0,w 3,w 2,w 11,w 86],hints 0xe558b47e377d9f64fa3c759d68de3c7f6a26719c5859c705c16719c85a166719c705c16719f67d887715e77201805dc805dc77201671c1671c3a8da168560685c5715a168619865a1685c5715a1671a1685da715a1685c5a860380ea4d2e0380d7290e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2⟩,
⟨35,6,[w 159,w 53,w 5,w 1,w 0,w 3,w 2],hints 0x751f37f5d4671f37e59c671c17059c685f37d1a1685c5715a1671a1685da8120480e2e78dd4755d56bd9c6759d6c9a1689a277201805dc6f5bd771d470d9c7059c715a1715a1775dd7a9dc7d99f7599f6719f67dc16859f685c567db0681a05719f⟩,
⟨35,7,[w 159,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x84a126f5bd8de3c7f59c705c16719c85a166719c705c1671637716e77201805dc805dc77201671c1671c3685c5715a168619865a1685c5715a1671a1685da715a1685c5e560380d6e90e0380e3880e3c8f6036bd9c6759d7a9dc775dd6c9a1689a2d2d8b4ae3751e3c671c1671c167d9f685c5685c5a9203a8603⟩,
⟨35,7,[w 53,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x75a3775a3c7d9f68f2377f5d67d9d667227672167d9f685a277ed9c7d99c671d6671c18f1c1705d669d9c8f19c67df667d4a8ddf3621f67d99f8dd9f67dd667d308f1d4621d67599f8f19fe199c6719f7059f67d9c67f86705c168609686197d9f6866097e1a17d9a168650685c5759c571650715a1759a1e199c671a1761a16859c68786761da7159f67da1621a16859f685c55cdc5e15f67da038de0380df680d728de3880de479172759d6e15e475e03759d780daf6be2b6719c8adaf676036719de15b06c20367d9f80db06818867da080db26ca0f685a183db268a03685a2a1e3784b987d9f6d46378decf7d9f69fe3c6f77d759bdd063c8f2c8759d6e19c17058c6719c631c1707866719cd2d887718b67d9f625c57158d685a1635c571588685a1e15886398b80e0362f8562f8580e03⟩,
⟨35,7,[w 53,w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x7d9f6759d68de3c7f59c705c16719c85a166719c705c1671636219f67e3796d9f67e3c9799f6719f67dc1685c5715a168619865a1685c5715a1671a1685da67da1685c5e160380d7290e0380e3880e3c8f6036bd9c6759d6c19f681a06c9a1689a2bd58b8de5b8de5b8f25e8f25e7059c7059c7719f715a1715a1a9203a8603⟩,
⟨35,8,[w 5,w 1,w 4,w 0,w 3,w 2,w 11],hints 0x5bd6faf5f6a863762df65b56db4dbda863c62dbd5b56d8de375be3c5be3c5b56d5bdfda899c6319ca89c1a89c1a89c1631c1a899ca899ca899c9ad9ca8a168de16a8a169ae16a899c8dd9ca899c9b59ca89c18f1c1a89c19b5c1a899c8f19c5999f5959f591dc5b9dc589dc499dc57d9f5b99f5b59f96d9f52e018de014fe0196e015b59f8dd9f5bd9f9799f4c5dc8f1dc481dc979dc5bd9f8f19fa8a016719ca899f7059fa899f6719fa8a01705c3a8da1635a1569c5619c5a8dc5635c5565a15c5a1a8da1931a144e198de19a8e19932195b5a18dda1a8da1941a15bdc58f1c5a8dc5941c55bda18f1a1a8aa26719ca89a1761a1a89a1671a1a8aa2761daa8dc567d9f3e9a1771a1a8da167da13d9c5771c5a86a162d8ba8603a8603a860362e03a8558a858ea86a190e43a86038de03a860390e03a84ec8de38a860391e03a84c98f23ca86a191e3da86038f203a86036bdafa862b6719ca862b6bd9da86036719da86a16c1b0a860367d9fa86036c1a0a84bd67da0a86036c9b2a860f685a1a860f6c9a2a8603685a2⟩,
⟨35,7,[w 5,w 1,w 4,w 157,w 0,w 3,w 2],hints 0x75a5b75a3c7d9f68f25b7f5d67d9d667212672167d9f685a127ed9c7d99c671d6671c18f1c1705d669d9c8f19cb3df67db9184a12d2df67da8784a12c01d66f6b08f1bda59d675b798f23ccc99c6718c85a166319c6733285a16771f67714c84a12621f67d9dc849dc621d6759dc8f1dc771d67716f8f23ccc99c671dc705c17719c67332705c36239867ddc62d9f68609686197d9f6866097e1a17d9a168650685c5759c571650715a1759a1cc99c671a1761a16859c68732761da8658d865a1621a16858d68619626197172b715a1771a16872b685c5771c5ca9f67da0384a0380df680d7284a1380de47916f759d6ca9e475e03759d780daf6be2b6719c8adaf676036719dca98b62e03caa0380d8b80d88ca98eca9ea7aa03771dc80dea77588771dd80db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 28,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5b56d5be425be3c5be3c5b56d7d9f6af99c8499cafa167d9f6afa16849fbaf99c7d99caf99c9b59caf9c18f1c1af9c19b5c1af99c8f19c5b59f7d99f5360184a01506017da015b59f8499f5bd9f9799f5bddc8f1dc5bddc979dc5bd9f8f19fafa016719caf99f7059faf99f6719fafa01705c3afda1825a15be197d9f6afe19825f85b5a17d9a1afda1941a15bdc58f1c5afdc5941c55bda18f1a1afabe6719caf9a1761a1af9a1671a1afabe761daafdc567d9f5bda1771a1afda167da15bdc5771c5af6bd7d9f6af60384a03af6037da03af4ed84a13af60391e03af56f8f23caf6bd91e3daf6038f203af6036bdafaf62b6719caf62b6bd9daf6036719daf6bd6c1b0af60367d9faf6036c1a0af4bf67da0af6036c9b2af60f685a1af60f6c9a2af603685a25bea15be37af58b7d9f65b68b5b5bdaf58b8f1bdafabe705c1af98c6719caf98c705c1afabe6719c5bd6e771dc5bd6f67d9f5bd68771dc5bd6e67d9f5bd6f715c5afd8d685a1afd8d715c55bd86685a1af6bd5bd8eaf58b80e03af58baf58baf6bd80e03⟩,
⟨35,7,[w 5,w 1,w 4,w 133,w 0,w 3,w 2],hints 0x6f6376f65e7d9f697a377f5bd7d9bd67227672167d9f685a277ed9c7d99c671bd671c1979c1705bd69d9c9799cc01f67dab88de12a75f67db808de37b21d675b886f5bdd2dd675a7f6f5bdccd9c6718c705c16319c67333705c1621f67da018de01805f68056d8de37805d6759326f5bd621d675a016f5bd8059c6722a705c18a99c67201705c16237d67e0162d9f68609686197d9f6866097e1a17d9a1685bd685c5759c5715bd715a1759a1ccd9c671a1761a16859c68733761da7158d715a1621a16858d685c5625c57160d715a1805a16860d685c5805c5cb1f67da038de0380df680d6d8de3880dcb72d6d6f5bdcb1cb6fa036f5be80daf6be2b6719c8adaf676036719dcb18b62e03cb20380d8b80d88cb18ecb20180603cb20380e0180d88cb16d80db26ca0f685a183db268a03685a2⟩,
⟨35,8,[w 35,w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5b56d5be425b56d8de375b5bd5b5bdb519c9ad9cb52168de16b52169ae16b519c8dd9cb519c6f59cb51c1b51c1b51c16f5a7b519cb519c5b59f96d9f5b6018de015b60196e015b59f8dd9f5bd9f7599f4cddc6f5bd489dc759dc5bd9f6f59fb52016719cb519f7059fb519f6719fb5201705c3b55a1931a15b6198de19b5619932195b5a18dda1b55a16f5a15bdc5759c5b55c56f5c55bda1759a1b52d46719cb51a1761a1b51a1671a1b52d4761dab55c567d9f3eda1771a1b55a167da13e1c5771c5b4ed390e43b4e038de03b4e0390e03b4d6d8de38b4e0372dcbb4d6d6f5bdb4ed372dbeb4e036f5beb4e036bdafb4e2b6719cb4e2b6bd9db4e036719db4ed36c1b0b4e0367d9fb4e036c1a0b4d6d67da0b4e036c9b2b4e0f685a1b4e0f6c9a2b4e03685a25b68b5b5f6b4d8b8ddf65b6a15b63cb4d8b6f5bdb52d485a16b518c6719cb518c85a16b52d46719c5b56e806015b56d67d9f5b56a806015b56d67d9f5b57186619b558d685a1b558d866195b56d685a1b4ed380e03b4d8bb4d8bb4d8b80e03b4ed35b58e⟩,
⟨35,9,[w 5,w 1,w 4,w 0,w 3,w 2],hints 0x5adbd8ddbd5a63c7d9f659e3c8ddfd559bd7d9bd6319c8499c632167d9f663216849fb6319c7d99c6319c6f59c631c18f1c1631c16f5a76319c8f19c5419f7d99f53a0184a0151a017da014e59f8499f4dd9f7599f4d1dc6f5bd4a9dc759dc45d9f6f59f632016719c6319f7059f6319f6719f63201705c3635a1825a1452197d9f663619825f8435a17d9a1635a16f5a1425c5759c5635c56f5c5421a1759a16318c6719c631a1761a1631a1671a16318c761da635c567d9f3f1a1771a1635a167da13e5c5771c562d8b7d9f662e0384a0362e037da0362cee84a1362e0372dcb62cca6f5bd62d8b72dbe62e036f5be62e036bdaf62e2b6719c62e2b6bd9d62e036719d62d8b6c1b062e0367d9f62e036c1a062cc067da062e036c9b262e0f685a162e0f6c9a262e03685a2⟩
]
def nodesGet (i : Nat) : Option Node :=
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
   if i<320 then
    nb9[(i-288)]?
   else
    if i<352 then
     nb10[(i-320)]?
    else
     nb11[(i-352)]?
def fastViews : Fast.Table View := ⟨37,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨365,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 37 = true := by decide +kernel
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
theorem cn352 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 352 13 = true := by decide +kernel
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
theorem mn22 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 365 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 352 13 mn21 cn352
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 365 = true := mn22
def rootViewIdx : Nat := 36

end SignedProjection

abbrev W128 := BitVec 128

def pt128 (m : ℕ) : X := fun i : Fin 7 => m.testBit i.val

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
  unfold norm128
  cases hw : w[0] <;> simp [hw]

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
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm]

theorem proj128_and (a b : F) : proj128 (comb true a b) = proj128 a &&& proj128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

theorem proj128_or (a b : F) : proj128 (comb false a b) = proj128 a ||| proj128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

def Holds128 (S : Finset W128) (w : W128) : Prop :=
  norm128 w = 0 ∨ norm128 w ∈ S

theorem holds128_comb (S : Finset W128) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds128 S (proj128 a)) (hb : Holds128 S (proj128 b)) :
    Holds128 S (proj128 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds128 (insert z S) (proj128 (comb t a b)) := by
  have h128 : ∀ (x y : W128) (hx : norm128 x = 0 ∨ norm128 x ∈ S) (hy : norm128 y = 0 ∨ norm128 y ∈ S),
      (norm128 (if t then x &&& y else x ||| y) = 0 ∨ norm128 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm128 (if t then x &&& y else x ||| y) = 0 ∨
        norm128 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W128, norm128 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm128 at hu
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
          rw [show (0 : W128) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W128) &&& y = 0 from BitVec.zero_and]; exact norm128_zero
      · left
        cases t
        · left
          change norm128 (BitVec.allOnes 128 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm128_allOnes
        · change norm128 (BitVec.allOnes 128 &&& y) = 0 ∨ norm128 (BitVec.allOnes 128 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W128) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W128) = 0 from BitVec.and_zero]; exact norm128_zero
      · left
        cases t
        · left
          change norm128 (x ||| BitVec.allOnes 128) = 0
          rw [BitVec.or_allOnes]; exact norm128_allOnes
        · change norm128 (x &&& BitVec.allOnes 128) = 0 ∨ norm128 (x &&& BitVec.allOnes 128) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm128 x ∨ x = ~~~(norm128 x) := by
      unfold norm128; cases h : x[0] <;> simp
    have ey : y = norm128 y ∨ y = ~~~(norm128 y) := by
      unfold norm128; cases h : y[0] <;> simp
    generalize hu_eq : norm128 x = u at hxm ex
    generalize hv_eq : norm128 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm128_not, norm128_zero, norm128_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm128, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W128) (hz : z ∈ SignedProjection.signedOps u v) : norm128 z = z := by
        unfold norm128; simp [signedOps128_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W128) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm128 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm128 (if t then x &&& y else x ||| y) = 0 ∨
            norm128 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj128 (comb t a b) = if t then proj128 a &&& proj128 b else proj128 a ||| proj128 b := by
    cases t
    · exact proj128_or a b
    · exact proj128_and a b
  rw [hc]
  exact h128 (proj128 a) (proj128 b) ha hb

theorem holds128_of_av {s : Set F} {S : Finset W128} (hS : ∀ g ∈ s, Holds128 S (proj128 g))
    {f : F} (hf : Av s f) : Holds128 S (proj128 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm128_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj128_not]; simpa [Holds128, norm128_not] using hS u hu

theorem prog_to_build128 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W128, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds128 S (proj128 g)) →
      norm128 (proj128 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm128 (proj128 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds128_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds128_of_av hS ha
    have hhb := holds128_of_av hS hb
    rcases holds128_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps128_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars128 : List W128 :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#128,
   0xcccccccccccccccccccccccccccccccc#128,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#128,
   0xff00ff00ff00ff00ff00ff00ff00ff00#128,
   0xffff0000ffff0000ffff0000ffff0000#128,
   0xffffffff00000000ffffffff00000000#128,
   0xffffffffffffffff0000000000000000#128]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem target_norm : norm128 (proj128 target) = 0xfffffffffca0cc00ffa00000f0000000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfffffffffca0cc00ffa00000f0000000#128 : W128) &&
      SignedProjection.vk v == 10 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_10 : ¬ CoreSigned.build SignedProjection.signedOps (0xfffffffffca0cc00ffa00000f0000000#128 : W128) 10 vars128.toFinset := by
  have shape : rootMatches128 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches128, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches128, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low11_target : Low 11 target := by
  intro k p
  by_contra hlt
  have hk : k ≤ 10 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm128 (proj128 target)) k vars128.toFinset := by
    apply prog_to_build128 p vars128.toFinset
    · intro u hu
      simp only [vars128, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
    · rw [target_norm]; decide
  rw [target_norm] at hb
  exact no_target_10 (SignedProjection.pad_build hk hb)

theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 11 ≤ t := by
  intro t ⟨⟨gs, o⟩, hF, hsize, hev⟩
  have hle : (gs.filter fun g => !isNot g).length ≤ gs.length := List.length_filter_le _ gs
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
  have hlow := low11_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_104627__k11_aux

theorem PEqualNP.Outside.V_meta_104627__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919894914936409795712417529856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919894914936409795712417529856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104627__k11_aux.upper, PEqualNP.Outside.V_meta_104627__k11_aux.lower⟩
