import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_112108__k12_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (340282366920938449240934081957729460224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [17, 13]⟩], 18⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 12 :=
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
abbrev View := Word × Fin 64 × Word × List Word × Nat × Nat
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

def cutCheckGo (m : Word) (a : Fin 64) (out : List Word) (zacc : List Word) : List Word → Option Nat
  | [] => some zacc.length
  | x :: xs =>
    let w := signedPin m a x
    if w == 0 then
      cutCheckGo m a out (if zacc.contains x then zacc else x :: zacc) xs
    else if out.contains w then
      cutCheckGo m a out zacc xs
    else none

theorem cutCheckGo_sound (m : Word) (a : Fin 64) (out zacc xs : List Word) {n : Nat}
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
      let v := labelAt (168 + ((enc / 16) % 8192))
      f v x && scanStream labelAt f v (enc / 131072) xs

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
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      exact ok.2 (singleton_list (nodupB_sound ok.1) h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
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
    (roots : passBlock (checkRootAt labelAt views nodes) 0 views.1 = true)
    (states : PassRange (checkNodeAt labelAt views nodes) 0 nodes.1)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound labelAt views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := block_at _ roots (i := j) (Nat.zero_le _) (by omega)
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := states j (Nat.zero_le _) hj
    simpa [checkNodeAt,ha] using ok

end SignedProjection.Fast


namespace SignedProjection
def wb0 : Array (BitVec 64) := #[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffffffff00000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xfffffffff0f0f0f0,0xffffff00ffffff00]
def wb1 : Array (BitVec 64) := #[0xaaaa0000aaaa,0xcc00cc00cc00cc,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a,0xffffffffffff0000,0xffccffccffccffcc]
def wb2 : Array (BitVec 64) := #[0xffffffffff00ff00,0xffffaaaaffffaaaa,0x4444444444444444,0x2222222222222222,0x7700770077007700,0x7777000077770000,0x7777777700000000,0xcccccccc]
def wb3 : Array (BitVec 64) := #[0xaaaaaaaa,0xf0f0f0f00000000,0xff00ff00000000,0xffff00000000,0x8888888888888888,0xaa00aa00aa00aa,0xcccc0000cccc,0xf0f00000f0f0000]
def wb4 : Array (BitVec 64) := #[0xf000f000f000f00,0xf0f0f0f0,0xdd00dd00dd00dd00,0xbbbbbbbb00000000,0xdddddddd00000000,0xbbbb0000bbbb0000,0xbb00bb00bb00bb00,0xb0b0b0b0b0b0b0b0]
def wb5 : Array (BitVec 64) := #[0xd0d0d0d0d0d0d0d0,0xdddd0000dddd0000,0x7070707070707070,0xffffccccffffcccc,0xffaaffaaffaaffaa,0xc000c000c000c0,0xa5000000a500,0xc300c300000000]
def wb6 : Array (BitVec 64) := #[0xc3000000c30000,0x848400008484,0xa5a500000000,0xa0a00000a0a0,0x82008200820082,0xfffff0f0fffff0f0,0xfff0fff0fff0fff0,0xaaaaaaaa0000]
def wb7 : Array (BitVec 64) := #[0xcc00cccc00cc00,0xff00ff00,0xffff0000,0x7777777770707070,0xeeeeeeeeeeeeeeee,0xf000f0f000f000,0xf0f0f0f00000,0xcccccccc0000]
def wb8 : Array (BitVec 64) := #[0xff00ff000000,0xaa00aaaa00aa00,0xff0000ff000000,0xff000000ff0000,0xff000000ff00,0xfcfcfcfcfcfcfcfc,0xfafafafafafafafa,0xf0f00000f0f0]
def wb9 : Array (BitVec 64) := #[0xf000f000f000f0,0xccccccccc0c0c0c0,0xaaaaaaaaa0a0a0a0,0xddddddddd0d0d0d0,0xdddddd00dddddd00,0xbbbbbb00bbbbbb00,0xbbbbbbbbb0b0b0b0,0x3333333330303030]
def wb10 : Array (BitVec 64) := #[0x5555555550505050,0xcc000000cc,0xaa000000aa,0xccc0ccc0ccc0ccc0,0xaaaaa0a0aaaaa0a0,0xffcc0000ffcc,0xdddddddd88888888,0xbbbbbbbb88888888]
def wb11 : Array (BitVec 64) := #[0xbbbb8888bbbb8888,0xdd88dd88dd88dd88,0xff00aa00ff00aa,0xff00ff00aa00aa,0xffff0000cccc,0xff00ff00cc00cc,0xffff0000aaaa,0x3333333333003300]
def wb12 : Array (BitVec 64) := #[0x5555555555550000,0xffffffff0000aaaa,0xffffffff00cc00cc,0xfff0fff0,0xffff00aaffff00aa,0xfffff0f0,0xff00ffccff00ffcc,0xee00ee00ee00ee]
def wb13 : Array (BitVec 64) := #[0xa5840000a584,0x7777770077777700,0xc300c300c000c0,0xc300c300820082,0xffff3333aaaa2222,0xc300c000c300c0,0xc3008200c30082,0xeeee0000eeee]
def wb14 : Array (BitVec 64) := #[0xc200c200c200c2,0xff00fff000f000,0xa5a50000a500,0xff0aff0aff0aff0a,0xa5a00000a5a0,0xfffff0f00000,0xff55ff55cc44cc44,0xa4a40000a4a4]
def wb15 : Array (BitVec 64) := #[0xffffccccffffc0c0,0xf0f0f000f0f0f00,0xffaaffaaffa0ffa0,0xc300c300c30000,0xffff0c0cffff0c0c,0x7777777777770000,0xa5a50000a0a0,0x7777777777007700]
def wb16 : Array (BitVec 64) := #[0xa5a500008484,0xffffffccffffffcc,0x7777444477774444,0xffffffffffffaaaa,0x3000300000000,0x7722772277227722,0xffffffaaffffffaa,0xcc00cc]
def wb17 : Array (BitVec 64) := #[0xaaaa,0xf0f0c0c0f0f0c0c,0xf0a0f0a0f0a0f0a,0x50500000000,0xffff0000ff00,0xff00ff00f000f0,0xffff0000f0f0,0xffffffffffccffcc]
def wb18 : Array (BitVec 64) := #[0xff00ff00ff0000,0xffffffff0a0a0a0a,0xffffff00,0xffffffff0c0c0c0c,0xaaaaaaaaaaaaa0a0,0x3333333322222222,0xffffffffccc0ccc0,0xaaaaaaaaaaaa0000]
def wb19 : Array (BitVec 64) := #[0xf0f0f0f0a0a0a0a,0xccccccccccc0ccc0,0xffffffffaaaaa0a0,0xff00aaff00aa00,0xf0f0f0f0c0c0c0c,0x5555555544444444,0xffffffffffffff00,0xe0e0e0e0e0e0e0e]
def wb20 : Array (BitVec 64) := #[0xffffffff00aa00aa,0xcccccccccc00cc00,0xffccffcc0000,0xcccc,0xffffffff0000cccc,0xaa00aa,0x3333333333303330,0xfffffff0fffffff0]
def wb21 : Array (BitVec 64) := #[0xcc00cc0,0xf0f0f0f0f000f00,0x60606060,0xc0cc0c0,0xa0a0,0x66006600,0xfafafafa,0xc000c0]
def wb22 : Array (BitVec 64) := #[0xffaaffaaffaaff00,0xf000f0,0x880088,0xf0f0,0x3322332233223322,0xa0000000a0,0xffffccc0ffffccc0,0xaa00aa0]
def wb23 : Array (BitVec 64) := #[0xffaaffa0ffaaffa0,0xc0000000c0,0xff00000,0xfcfcfcfc,0xff00000000,0xffffaaaa,0x5555444455554444,0xffccffcc]
def wb24 : Array (BitVec 64) := #[0x66660000,0x50000000500,0x8888,0xf0f0f0f0f0f0000,0x5555555555555050,0x44440000,0xf00f000,0xa0aa0a0]
def wb25 : Array (BitVec 64) := #[0x22002200,0xffffccccffffcc00,0x3000000030000,0xffccffccffc0ffc0,0xddd0ddd0ddd0ddd0,0xfff00000fff0,0x3333330033333300,0xb0b0b080b0b0b08]
def wb26 : Array (BitVec 64) := #[0xfa00fa00fa00fa,0xeeeeeeeee0e0e0e0,0x5555550055555500,0xffff3333f0f03030,0xdddddddddddd0000,0xffff0000ffffaaaa,0xbb00bb00b800b8,0xbbbbbb88bbbbbb88]
def wb27 : Array (BitVec 64) := #[0xbbbbb0b0bbbbb0b0,0xd0d0d080d0d0d08,0xffffccccf0f0c0c0,0xdddddd88dddddd88,0xddddddddd8d8d8d8,0x7777777744444444,0xffffaaaaffffa0a0,0xff55ff55f050f050]
def wb28 : Array (BitVec 64) := #[0xdddd0000d8d8,0xff00f000ff00f0,0x6666666666666666,0xaaaaaaaa88888888,0xf00000000,0xeeeeeeee,0xffaaffaaf0a0f0a0,0xbbbbbbbbbb00bb00]
def wb29 : Array (BitVec 64) := #[0x88888888,0xfcfc0000fcfc,0xff000000cc,0x7777777722222222,0xcccccc00cccccc00,0xbbbbbbbbb8b8b8b8,0xff00ff00ffccffcc,0xff000000aa]
def wb30 : Array (BitVec 64) := #[0xcccccccc88888888,0xaaaaaa00aaaaaa00,0x80400000804,0xa0500000000,0x555544445f5f4c4c,0xff00ffaa000000,0xffff0000ffcc,0x90000000900]
def wb31 : Array (BitVec 64) := #[0x8484,0x330000,0x9900,0x404010100000000,0x7700777777007700,0x90900000000,0x333333000000,0xc000300000000]
def wb32 : Array (BitVec 64) := #[0x4488,0x201020100000000,0xbbbbbbbbbb88bb88,0x332233223f2a3f2a,0xff00ffffff00ffcc,0xfffffffffffff0f0,0xfffffffffff0fff0,0xc30000,0xf000000,0xc300000000,0x40401010,0xfafa0000fafa,0x3000c0,0xf000000000,0x500005000000,0xccccc0c0ccccc0c0]
def wb33 : Array (BitVec 64) := #[0xf0f0000,0x400000404000004,0x44444444,0x41000000410000,0x8000200080002,0x900090,0x2000200080008,0xa0000a0,0x30000000c0000,0x404000004040000,0x400010004000100,0xff55ff55ff44ff44,0x44001100,0x200000202000002,0x55000000000,0x2000200020002]
def wb34 : Array (BitVec 64) := #[0xeeaaeeaa0000,0xff00cc00ff00cc,0x201000002010000,0xc000000c0,0xddd8ddd8ddd8ddd8,0xffff3333ffff3030,0xffffffffaaaaaa00,0x8400000084,0x55005500000000,0x20402040,0x333300000000,0xc0000000c0000,0x50000000a00,0x77007700000000,0x9090,0xff00ffff000000]
def wb35 : Array (BitVec 64) := #[0xff000000,0xf0f0fffff0f0fcfc,0x22110000,0x7777007777770000,0x777700007700,0x707070007070700,0xff55ff55ff50ff50,0x212100000000,0x500000500000000,0x202000002020,0xffff3333ffff2222,0xf0f0fcfcf0f0fcfc,0xa500000000,0xffaa0000ffaa,0xf000f00,0xa0000000a00]
def wb36 : Array (BitVec 64) := #[0x5500,0xfcf0fcf00000,0xcc0000,0x300000300000000,0xddddddd0ddddddd0,0xaaa0aaa0aaa0aaa0,0xf0fff0fff0faf0fa,0xffff00ffffff00aa,0x44000000440,0xff00cc0000,0x77007700770000,0xffffaaaaf0f0a0a0,0x41004100000000,0x50005000000,0x30000003000000,0xffaacc88ffaacc88]
def wb37 : Array (BitVec 64) := #[0x505000000000,0xa0a0a0a,0x40402020,0xccc0ccc0,0xfc00fc00fc00fc,0xf0faf0faf0faf0fa,0xc0c0c0c,0xffffffffcccccc00,0xffff0000fafa,0xffffffff000000aa,0xffffffff000000cc,0xcc00cc000000,0xaaaaa0a0,0xee000000ee,0x55005555000000,0x80800000808]
def wb38 : Array (BitVec 64) := #[0xb0b0b000b0b0b00,0xbb00bb00b000b0,0xbbbbbbb0bbbbbbb0,0xbbbbb8b8bbbbb8b8,0xdddd0000d0d0,0xdddddddddddd8888,0xffffcccc0000,0xd0d0d000d0d0d00,0x70707070,0x2002000020020,0x777700000000,0x30003000000000,0xffffff000000,0xaa0000aa000000,0x3000003000000,0xaa00]
def wb39 : Array (BitVec 64) := #[0x9000000090000,0x220088,0xffccffccf0c0f0c0,0x500000005000000,0x40400000808,0x200020002000200,0x2000202000200,0xff00ff000000aa,0x20002002000200,0xa000000a0,0xfa00f0fa00f000,0xee00ccee00cc00,0xbbbbbbbbbbb0bbb0,0x50a0,0x40404040000,0x820082]
def wb40 : Array (BitVec 64) := #[0x40004000400040,0x8200000082,0xfffffffffafafafa,0x44002200,0x990000,0x210000002100,0xffffcc000000,0x40400000404,0xff00ff00fc00fc,0x9000900000000,0x8000800080008,0x22440000,0xddddddddddddd0d0,0xff00ffaa00aa00,0xc0000c0,0x300000003000000]
def wb41 : Array (BitVec 64) := #[0x20102010,0xfffffffffcfcfcfc,0xa500,0x404004040000,0x3003000000000,0xffff000000cc,0xf0f0f00,0xff0000aa00,0xff00ff00ff00aa,0x3000200030002,0xf0f0c0c,0x212100002120,0xa584,0xff0000000000,0xcccc0000,0xc300c300c200c2]
def wb42 : Array (BitVec 64) := #[0xff00cc000000,0xf0f00000000,0xc200c2,0xc3000000c2,0x212100002100,0x3000300020002,0xc300c2,0x41004000410040,0x303030303000300,0x212100002020,0x505050505000500,0xffff0000fffffff0,0x500000505000005,0xf3f3f3f3f3f3a2a2,0xc30082,0x41004100400040]
def wb43 : Array (BitVec 64) := #[0x41004100410040,0xc300c0,0xfa00fa0,0xa5a50000a5a0,0x30002002000000,0x50500000500,0x7755775577007700,0xc300c300c30082,0xc300c200c300c2,0xff003300aa0022,0xffaaaaaa0000,0xa4a4,0xaaaaeeeeaaaaeeee,0xf0f0fcfc,0x3333333300000000,0xffff0c0c]
def wb44 : Array (BitVec 64) := #[0xcc44cc44cc44cc44,0xc0c0c0c0,0xf050f050,0xffffffffffff00aa,0xff0aff0a,0xa0a0a0a0,0xcccccc0000,0xffffc0c0,0xf5f5f5f5f4f4f4f4,0xffaaeeaa0000,0xc300c3,0x301030103000300,0x3300ff000000,0xa5000000a0,0x330033000000,0xaa00aaaa000000]
def wb45 : Array (BitVec 64) := #[0xee00eeee00cc00,0xff000000000000,0xcc00cc00c000c0,0xaa00aa00,0xff0000aa000000,0xf0000000f0,0xff000000ffcc,0x3333333333330000,0x77007700700070,0x3333333333223322,0x5555000055550000,0x7070700,0x9000900090009,0x77007700740074,0xf000f000a000a,0x7777777772727272]
def wb46 : Array (BitVec 64) := #[0x777700007272,0x7777333377770000,0x7373737370707070,0xcccc00000000,0x54000000400,0x707070700000000,0xffffffff00ff00aa,0xffcc00000f0c,0xf0c00000f0c0,0x3000303000300,0xff550000cc44,0x55005500550000,0xff000000ff00aa,0x7777777777777777,0xcc00cc00880088,0xff00aa000f000a]
def wb47 : Array (BitVec 64) := #[0xfff0,0x980080,0x5555555555554444,0xc2000000c2,0xaaaa00aa00,0xf0f0f0e0e0a0c00,0x505050500000000,0xf050f050f000f00,0xd000d000c000c,0x41004100410041,0xf0f00000a0a,0xf0a0f0a00000000,0x101010100000000,0x7777770070707000,0xe0e0e0e,0xe0e0e0e00000000]
def wb48 : Array (BitVec 64) := #[0x505050504040404,0x7777777774747474,0x4040404,0x5000500,0x3030000,0xffff0000ffff,0xf0fc0c0,0x3000300030000,0x41004100410000,0xffffffff0f0f0f00,0xee00eecc00cc00,0xf0a0f0a,0x404010104040101,0xf8f8f8f8,0x505050505050000,0xff00ccee00cc00]
def wb49 : Array (BitVec 64) := #[0xff00cccc00cc00,0xff00aaaa00aa00,0xff00aa,0xaa00aa00000000,0x550000ff000000,0xffccff000000,0xffffaaaaffff8888,0x55000055000000,0x77777700,0xef00c80,0xf000f0f0f000f00,0xc000f000c000c,0xc3000000c0,0xf0f000f0f0f0000,0xa0f00000a0a,0xbbbbbbbbbbbbbbbb]
def wb50 : Array (BitVec 64) := #[0xf0f00000f00,0xf0f0f0000000000,0xcccccccccccc0000,0xf0f03030,0xf0f03030f0f0000,0xf5f5f5f5f5c4f5c4,0xb0b00000a0a,0xf0f00000c0c,0x7777777777707770,0x3300333333003300,0xc300c300c300c3,0xa5a5,0xc300c200c20080,0x50500000504,0xe0af080,0xff00eefe00fc00]
def wb51 : Array (BitVec 64) := #[0xff00aaff000000,0xd0d0d0d0c0c0c0c,0x66666666,0xfefafc80,0x3300cc,0xffee0000fc80,0xfffffff0,0xddddddccdcd8dc80,0x7070777770707070,0xffcc,0x88008800880088,0xffff000000aa,0xeeeeeee0eeeeeee0,0xd0d0d0d0,0xdd000000dd0000,0x888800008888]
def wb52 : Array (BitVec 64) := #[0xb0b0b0b0,0xf0f0f0f0fafafafa,0xbb000000bb00,0xfefefefefefefefe,0xffeeffeeffeeffee,0xf0f0f0c0f0f0f0c,0xffffffffeeeeeeee,0xf0f0f0f0fcfcfcfc,0xff00ff000a000a,0xc200000080,0xffcccccc0000,0xffffffff0e0e0e0e,0xffeeffeeffeeffcc,0x9880,0x3000300030002,0xff00ff00ff00ff]
def wb53 : Array (BitVec 64) := #[0xf0,0x55aa,0xffffeeeeffffeeee,0xeeeeaaaa0000,0x33ff00000000,0xf0000f0,0x333300003300,0x22102000,0xc000200080000,0xfff5fff5ffc4ffc4,0xa400000080,0x30003003000300,0xa5a4,0xeaeaeaea,0xaa0000aa00,0x504004000000]
def wb54 : Array (BitVec 64) := #[0x201020102010201,0xffffffeefefafc80,0x3333333033333330,0xcccc0000c0c0,0x3002000020000,0xc0c0f0f0c0c0c0c,0xf0fcf0fcf0fcf0fc,0xa5a40000a480,0xff00ff00fffffff0,0xaaaa2222aaaa2222,0xffffffff0000ffcc,0xffffffffff00ffcc,0xffff00ccffff00cc,0xaaaa8888aaaa8888,0xffffffffffffcccc,0xfffffffff0f0fcfc]
def wb55 : Array (BitVec 64) := #[0xff00ff000000cc,0xaaaa0000aaaa2222,0xffff0000ffffcccc,0xffffffffaaa0aaa0,0x5550555055505550,0xffffffffccccc0c0,0x222222222a2a2a2a,0x3333303033333030,0x5544554455445544,0xecececec,0xeeeeeeeeecececec,0x444444444c4c4c4c,0xeeeeeeeeeaeaeaea,0xaaaaaaaaaaa0aaa0,0xeeeaeeea,0xeeeeeeeeeeeaeeea]
def wb56 : Array (BitVec 64) := #[0x22222222222a222a,0xeeeeecec,0xffffeeeeffffeeaa,0xeeeeeeeeeeeeecec,0x4444444444444c4c,0xaaaaaaaaaa00aa00,0x5555555555005500,0xffff3333ffff3300,0xff00ffaaff00ffaa,0xfffffffff0faf0fa,0xf5f5f5f5c4c4c4c4,0xcc88cc88cc88cc88,0xffff3322ffff3322,0xffaa3322ffaa3322,0xffffffff0f0a0f0a,0xffffffff0f0f0c0c]
def wb57 : Array (BitVec 64) := #[0xffaaffaa,0xcceecceecceeccee,0xaaccee00aaccee,0xfafaf0f0fafaf0f0,0xffffffffaaaa0000,0xaaaa0000aaaa0000,0xaa00aa00a000a0,0xf0f0fafaf0f0fafa,0x7777777777777070,0xfffff3f3ffffa2a2,0xffffccccaaaa8888,0xfcf0fcf0fcf0fcf0,0xcc00cc00cc00cc00,0xfffcfffcfffcfffc,0xfcfcfcfcf8f8f8f8,0xffccffccff88ff88]
def wb58 : Array (BitVec 64) := #[0xf3f3f3f3f2f2f2f2,0xccccccccccccc0c0,0xcc00cc00cc44cc44,0xff55ff55ff55ff00,0xff00ff00ffaaffaa,0xfffffcfcfffffcfc,0xffff00000c0c,0x7575757570707070,0x5555555500000000,0xfffffafafffffafa,0x9999,0x44442222,0xff00ee00fa0080,0x44441111,0x50400000800,0xf000f000c000c]
def wb59 : Array (BitVec 64) := #[0x5555005555550000,0xc300000082,0x3232323232323232,0xffffffffffaaffaa,0xff00fff0,0x5000500000000,0xa5a50000a5a5,0xf3f3f3f3a2a2a2a2,0xf0ff0f0,0x7077707770707070,0xa5a50000a584,0xf0f0c0c00000000,0xff00ffff00ff00,0x505005050000,0x5555111155550000,0xffffffff0000]
def wb60 : Array (BitVec 64) := #[0x5500ff00000000,0xaaaa00008888,0xdddddddddddddddd,0xcc00cc0000,0x44401000,0xffffffff,0x212000002000,0xbbbbbbaababab880,0xa5a0,0x212000002120,0xa0f0a0f0a0a0a0a,0xa5a50000a4a4,0xa5000000a4,0xa4000000a4,0xf0faf0fa,0xa5a40000a5a4]
def wb61 : Array (BitVec 64) := #[0xff55cc44ff55cc44,0x303030303030000,0x50400000504,0x9000800080000,0xc300c300c300c0,0xffffffffffffffff,0x303030300000000,0x55000000550,0xfafafafaf8f8f8f8,0xcccccc000000,0x5454545454545454,0xf000f000f0000,0x212100002121,0xa500000084,0xe000080,0x50505050000]
def wb62 : Array (BitVec 64) := #[0xaaaa0000a0a0,0xffa0ffa0,0xf000f00000000,0x50500000505,0xff00f0,0x50500000a0a,0x5480,0x50404000000,0x3333222233332222,0x50400000400,0x201020002000000,0x404010004000000,0x500000404000000,0x30300000000,0xf0f0f000,0x300000303000003]
def wb63 : Array (BitVec 64) := #[0x30003000c000c,0x22442244,0xf000000f0,0x90800000800,0x22402000,0x3300330033003300,0x300030303000300,0x990099,0xb0b0b0b0a0a0a0a,0xa480,0xff00ff0,0x44402000,0x5555555055555550,0x50500000404,0xffeefefa0000,0x3311331133003300]
def wb64 : Array (BitVec 64) := #[0x66626400,0xe000000080,0x777700007070,0xeeeeeeaa0000,0x3000202000000,0xa880,0xfffafffafffafffa,0x300000202000000,0xa0500000a05,0xc0003000c0003,0x3000300030003,0xf0f0f0f0f0f0f0f,0xff55ff44ff55ff44,0x64646464,0x505010105050000,0x7777776676727400]
def wb65 : Array (BitVec 64) := #[0x303030302020202,0x22112211,0xa0400000800,0xc20080,0xf000a000f000a0,0xc3000000c3,0x505000505050000,0xf0f0f0a0f0f0f0a,0xffffffffcc00cc00,0x41004000400000,0xa5000000a5,0xe00000080,0xffff00f0,0x90900000909,0x3000200020000,0xffaaffaacc88cc88]
def wb66 : Array (BitVec 64) := #[0x320080,0xc80080,0x3003000030030,0xffffcccc,0x3000200080000]
def wordsGet (i : Nat) : Option (BitVec 64) :=
 (if i<272 then (if i<128 then (if i<64 then (if i<32 then (if i<16 then (if i<8 then wb0[i]? else wb1[i-8]?) else (if i<24 then wb2[i-16]? else wb3[i-24]?)) else (if i<48 then (if i<40 then wb4[i-32]? else wb5[i-40]?) else (if i<56 then wb6[i-48]? else wb7[i-56]?))) else (if i<96 then (if i<80 then (if i<72 then wb8[i-64]? else wb9[i-72]?) else (if i<88 then wb10[i-80]? else wb11[i-88]?)) else (if i<112 then (if i<104 then wb12[i-96]? else wb13[i-104]?) else (if i<120 then wb14[i-112]? else wb15[i-120]?)))) else (if i<192 then (if i<160 then (if i<144 then (if i<136 then wb16[i-128]? else wb17[i-136]?) else (if i<152 then wb18[i-144]? else wb19[i-152]?)) else (if i<176 then (if i<168 then wb20[i-160]? else wb21[i-168]?) else (if i<184 then wb22[i-176]? else wb23[i-184]?))) else (if i<224 then (if i<208 then (if i<200 then wb24[i-192]? else wb25[i-200]?) else (if i<216 then wb26[i-208]? else wb27[i-216]?)) else (if i<240 then (if i<232 then wb28[i-224]? else wb29[i-232]?) else (if i<248 then wb30[i-240]? else (if i<256 then wb31[i-248]? else wb32[i-256]?)))))) else (if i<544 then (if i<400 then (if i<336 then (if i<304 then (if i<288 then wb33[i-272]? else wb34[i-288]?) else (if i<320 then wb35[i-304]? else wb36[i-320]?)) else (if i<368 then (if i<352 then wb37[i-336]? else wb38[i-352]?) else (if i<384 then wb39[i-368]? else wb40[i-384]?))) else (if i<464 then (if i<432 then (if i<416 then wb41[i-400]? else wb42[i-416]?) else (if i<448 then wb43[i-432]? else wb44[i-448]?)) else (if i<496 then (if i<480 then wb45[i-464]? else wb46[i-480]?) else (if i<512 then wb47[i-496]? else (if i<528 then wb48[i-512]? else wb49[i-528]?))))) else (if i<672 then (if i<608 then (if i<576 then (if i<560 then wb50[i-544]? else wb51[i-560]?) else (if i<592 then wb52[i-576]? else wb53[i-592]?)) else (if i<640 then (if i<624 then wb54[i-608]? else wb55[i-624]?) else (if i<656 then wb56[i-640]? else wb57[i-656]?))) else (if i<736 then (if i<704 then (if i<688 then wb58[i-672]? else wb59[i-688]?) else (if i<720 then wb60[i-704]? else wb61[i-720]?)) else (if i<768 then (if i<752 then wb62[i-736]? else wb63[i-752]?) else (if i<784 then wb64[i-768]? else (if i<800 then wb65[i-784]? else wb66[i-800]?)))))))
def w (i : Nat) : BitVec 64 := (wordsGet i).getD 0
def q (xs : List Nat) : List (BitVec 64) := xs.map w
def n (v k : Nat) (xs : List Nat) (h : Nat) : Node := ⟨v,k,xs.map w,h⟩
def lb0 : Array Nat := #[3104,2568,4356,1804]
def lb1 : Array Nat := #[2592,4416,8452,3088]
def lb2 : Array Nat := #[1816,1812,4110,5136]
def lb3 : Array Nat := #[8712,4126,5184,8576]
def lb4 : Array Nat := #[8832,6436,2828,4876]
def lb5 : Array Nat := #[6728,6496,10272,6752]
def lb6 : Array Nat := #[8468,10368,2852,12416]
def lb7 : Array Nat := #[4162,3348,4166,9492]
def lb8 : Array Nat := #[12352,4936,5656,8728]
def lb9 : Array Nat := #[3364,4198,4388,4150]
def lb10 : Array Nat := #[5704,8972,4102,9752]
def lb11 : Array Nat := #[2632,4134,2596,9616]
def lb12 : Array Nat := #[9872,4266,5396,3108]
def lb13 : Array Nat := #[3608,8484,8776,4278]
def lb14 : Array Nat := #[4282,4142,5248,3200]
def lb15 : Array Nat := #[2572,4098,4262,8460]
def lb16 : Array Nat := #[2584,4286,4364,4372]
def lb17 : Array Nat := #[5513402,10336,10532,4114]
def lb18 : Array Nat := #[5513406,12872,5192,4118]
def lb19 : Array Nat := #[1800,1796,4246,6557878]
def lb20 : Array Nat := #[5443766,4250,6488246,5505206]
def lb21 : Array Nat := #[3092,5517494,5509302,6553782]
def lb22 : Array Nat := #[7264,3096,6492342,5140]
def lb23 : Array Nat := #[5439670,5443754,5144,5374122]
def lb24 : Array Nat := #[5443734,14432,5443738,4270]
def lb25 : Array Nat := #[5509306,5505214,2656,6488250]
def lb26 : Array Nat := #[4190,8716,6422698,6492346]
def lb27 : Array Nat := #[4106,6492330,5505210,5443770]
def lb28 : Array Nat := #[11408,5509310,4122,5505194]
def lb29 : Array Nat := #[13456,5509290,6488234,4274]
def lb30 : Array Nat := #[5264,3360,5439674,6426794]
def lb31 : Array Nat := #[5696,3216,5447850,4412]
def lb32 : Array Nat := #[6488254,6553786,6426806,6492350,5308586,4254,6422710,6422714,3136,5378230,4448,6557886,5439678,5439658,5513398,5378218]
def lb33 : Array Nat := #[6426814,6557882,6553790,5374134,5378234,5447862,5517482,5513386,5374138,2560,2588,5578946,4290,5447866,5378238,5517498]
def lb34 : Array Nat := #[5374142,4174,5443774,2688,4182,1808,5308598,12432,6561978,6553770,5447870,10384,6557866,5517502,4258,4352]
def lb35 : Array Nat := #[5651046586,7870812342,7870808246,6561982,4226,4206,4154,8572,4480,9600,4636025018,9856,4158,2888,10276,5652025526]
def lb36 : Array Nat := #[5652086966,12360,5651046590,5308602,7312,4631830718,5378202,5378198,4631830714,3116,12384,5216,5578950,5308606,4636025022,4325558]
def lb37 : Array Nat := #[4424,4329654,5578954,5719199926,7475382,7865630902,5723324598,4294,2624,5574858,4298,7471286,7869763766,8848,5439638,5574854]
def lb38 : Array Nat := #[8592,5439642,4631830710,7853056186,4635959478,7857250490,6422682,5513390,4456618,6422678,7857250494,7853056190,8828,6426774,6492354,4460714]
def lb39 : Array Nat := #[6426778,5447834,5196,5447830,6488258,6553794,7602346,7606442,3168,2848,6488214,6488218,5647827134,7296,6561974,6623426]
def lb40 : Array Nat := #[6619330,5574850,5647831226,8448,6496438,5509322,6566058,7869694134,7540890,6557890,5443782,5580718250,5570754,4636025014,6561962,5580656810]
def lb41 : Array Nat := #[5513394,4631765174,6566070,5650976938,7540886,7865503926,5646713002,6357174,5643636922,5374102,7614646,5374106,6488266,6553798,4631765178,5721231542]
def lb42 : Array Nat := #[7545002,6488262,6492,2880,5717098678,6492310,5517510,7857176758,6357178,5647827130,7405750,7853052086,3112,7610538,4391094,7614634]
def lb43 : Array Nat := #[4703199426,7405758,4699005122,6553802,4631834810,2824,5639438526,7861375162,6496426,5643636906,4460726,4631834806,6492314,7536826,5723328698,8704]
def lb44 : Array Nat := #[5639372970,4170,6557894,5647831230,1920,5723324606,5646778554,7861436586,4635959486,7865634986,4636029110,4636029118,4325546,7853052094,5517506,7540906]
def lb45 : Array Nat := #[5722284202,7471274,5443778,4395178,7857242298,5509314,5722276026,7540918,5572264118,7861371070,7614638,7606454,6426822,5443786,4408,6426810]
def lb46 : Array Nat := #[7853060266,7614642,6357182,7536822,5439682,7857250474,7869628586,5517514,6492362,7602358,6357162,5722276022,7405738,7853056182,5643571382,7475350]
def lb47 : Array Nat := #[5776,5722280106,5650981034,4395190,7857184950,4395194,7852986554,4456630,4868,4384,5646786730,7614650,5509318,6619334,7405754,5648953530]
def lb48 : Array Nat := #[7924424902,12476,5722210474,6422718,5646782654,5505218,7540926,7857242282,7610550,7857176766,7853052090,5646717098,4391082,6492358,5505226,5650981046,5570758,5650972842,6566074,7853052074,6619338,4260022,7602362,5439686,8544,7790067866,4325562,7869767850,4460730,7672006,4928,5651038394]
def lb49 : Array Nat := #[5721166006,6422726,6557898,6496442,7606458,7606462,8836,5716967606,5722415298,5651046582,5722280118,7672010,6404,7861440682,5646856378,5570762,3472,4640145590,7545014,4640215222,7865630890,7857242302,5722280126,4699005126,4329642,6788677814,7602366,5723328682,7545018,7865639098,6426818,4699005130]
def lb50 : Array Nat := #[4360,4202,5722284214,7865635002,6426826,7866552490,4329662,4325566,5722144938,5579673770,7475354,5718220994,7866548394,7790067862,6422730,7471290,5719064758,5308610,7861440694,4391098,8512,6788747446,4631826614,4456638,5723259066,7869767866,5651042494,4636029098,4329658,5723259050,5723263158,5579604138]
def lb51 : Array Nat := #[3712,6583226550,6649295030,5504,6712209590,7475390,5717102778,6422722,7861371062,7865434298,7540922,5646856382,7865630906,5188,6623434,5723263166,7857111222,7870742698,5760,7865639102,5378246,5648953534,5505159338,6797070506,7610554,7857250486,8800,7870808250,10304,6721634486,5650976954,4640014518]
def lb52 : Array Nat := #[5378250,6654464182,7865630910,6646137018,6566078,5509484726,5649928374,6797000874,8736,7869767870,5722415302,6578962614,5576523946,4635951286,3072,5715005622,4456634,5649989814,6623430,7865635006,7614654,3456,4631830698,7870812330,7870812350,6464,5378242,4460734,5715001526,5723328702,7924424898,5723324602]
def lb53 : Array Nat := #[5786672763066,6688,6579028138,5650972862,4522178,7857254582,5717098686,4636025002,10396,5786672763070,5714935990,5505220790,7857111210,7861371066,5646713014,5576528054,7861448886,5505155242,6650335402,5505286326,12928,5447878,4526274,7536830,5520,5786672758974,5786672758970,7857242294,5719195830,4811786559674,5587138,10624]
def lb54 : Array Nat := #[6650335422,5513410,5646782650,5639504062,7853060278,7852986538,4391102,7852990646,5648941234,4635959466,5652086978,5722280122,5714940086,8540,4395202,5718016170,5723328694,5648945326,5643702458,6496446,5716971702,7540934,5439690,9088,4631765162,5650972854,7861371050,7865499830,5646647486,4631834794,7865639094,5720113334]
def lb55 : Array Nat := #[7852921014,7545022,8127220293822,5647900858,5374154,3728,5509419190,5576528058,5712904362,5447874,5724311734,5505222,7857254570,3656,7865634998,5646778558,7606474,6646145210,5718016182,8456,7924424906,5374150,5718221002,5438046378,5639504054,5642588346,5576528042,5721161910,5513418,7924433098,5714940074,5579608246]
def lb56 : Array Nat := #[5718020278,7865503914,4456642,14464,5722214582,6784,5719064746,5583042,7869698230,7869759670,5374146,5652025538,7861440698,7602350,5575413942,4648538282,7857111226,5638389946,5717950650,7861436602,5642522806,5789388998,4648403114,4395198,4395158,2820,7920230594,5652025542,7937917122,7852921018,5718020282,5647761594]
def lb57 : Array Nat := #[7857176746,5587142,7852986558,7852986550,7869628606,7852921022,7937921218,4631761082,5716050090,5572329662,5647765694,5720248490,5650976958,5722276030,5513414,7852921002,5722144958,5638324406,5638389950,6783508670,5639438522,4631826618,3376,5719199930,5646786746,5580791978,5651042486,7853060282,4703199430,3332,6779314362,7861375166]
def lb58 : Array Nat := #[5722210486,3352,5650972858,4816081526974,2564,5571215542,7870808254,7870812346,7857176762,4698939586,5643636926,6650339518,5652091082,5643702454,7610558,5576593594,7868649654,7857184954,4178,6780358838,7924428998,6646137022,7869767862,5438116010,5580796074,7869763770,5929337888954,7853056170,4636016830,4648468650,5648945330,7864451254]
def lb59 : Array Nat := #[5651038410,6472,5576462486,6859071682,5646717114,7865503930,8114616410302,5505286314,5639438506,5715005634,9800,7865434282,4720885954,4900,8127362900154,7869698234,6784483510,5648941230,5718220998,7920226502,7865499838,5788891619518,6646145214,5718155454,5715013802,6627522,5793648842,7861448874,5638389930,7869759678,5650972870,5647900862]
def lb60 : Array Nat := #[5716,9508,5724377270,7865639082,8110321443002,5645668538,5645664446,5929342083262,5578621098,5646647482,7852990654,5714936010,7606450,5709766842,5648,5575413946,5721227450,7861239978,7857254586,5720244406,5723263146,4468918,5447882,5722276010,5715001542,5722415306,7795249322,6627526,5641543830,7868645558,3344,7475398]
def lb61 : Array Nat := #[6357142,8127220293818,4720955586,7853060286,5714936002,5576462490,4640149686,7864455350,4260030,4703068354,5438185662,7857111230,7790002326,5718020266,5572329654,6528,5722214570,7405718,7405722,5788891619514,5646713018,6780293306,5641543834,5576593578,6650335418,7799505066,5717102762,4872,5638324394,7869694138,7857254590,5574365370]
def lb62 : Array Nat := #[7869628602,4698943682,6863265986,5723324586,7869694142,5718155450,5576597690,5642588330,6577914038,4097,5646786750,3285,5789524162,6784483518,8127291596986,4093,5572264126,7937917126,5576528062,7870808234,5710819510,7869759658,7475402,5785329858,5571215550,7865499818,4711588034,5642588350,5712908482,1824,7540938,5719204010]
def lb63 : Array Nat := #[4703137986,8127287402682,5709693126,8480,5438185658,6583161018,5509484714,7857184938,5648953522,5648953518,1893,5583050,5722214586,6783508666,7920226506,5721227434,5717098666,1837,7869763754,5645734038,7852990634,5716971690,7861436606,6867325126,5651046602,5705572542,5721165994,5713891530,4636029114,4186,5793583302,5715001538]
def lb64 : Array Nat := #[7861440702,5572395198,5579608218,4640211126,5793448130,5572395178,5779030210,2912,5710745794,5645734042,6582177974,7942111434,5576462522,3289,4960,2077,5579604154,7861375146,5639504058,8768,5719195838,5712838850,5859754381514,5713585901738,5646713022,6650339514,5650981062,5579673754,5778964674,6796017846,4395162,7937917130]
def lb65 : Array Nat := #[4456646,5642522794,4716691650,5583046,5579673750,7869698218,6627530,5505220798,7935824066,7724077238,5587146,5643571370,3933,5652,3513,3885,5713957066,6867390666,3401,4631834814,4636016826,4260026,6664,7786922166,5718016190,5308566,5579608214,5651038378,1856,5435949246,6583226538,7869694122]
def lb66 : Array Nat := #[7606470,5647765690,4635951294,3833,4631826622,6420,5435953338,7942176966,3741,5643702462,5713514660010,2133,5578559658,5646717118,6646137002,5859754381510,5855459348682,4391114,5707673782,3628,5713957062,5712838826,7870746794,8127362900158,4698943690,3305,3893,5722345674,5572395194,4711583938,6780367030,3137]
def lb67 : Array Nat := #[3133,7920230598,7943160002,6650405058,8127287402686,5570166974,3797,5710811330,7868711094,5712842934,5706547394,5647761598,2573,9876,2869,4213,1828,4194,11360,3313,5712908458,5714935994,3481,4153,5652021450,6784417962,6692,3777,2461,5576593598,3405,5572329670]
def lb68 : Array Nat := #[5572329658,4715643074,5793517770,5710676138,6720,5789388994,3297,6680,7785877658,5639504042,7938969794,7920160966,5572403390,5652086982,6864175298,5710741694,3329,5722407110,5365,3453,4725,5081,3321,5720047798,7942176962,3937,3437,5373,5393,5120,4698939590,4101]
def lb69 : Array Nat := #[5643702442,5782373535914,4685,5722144954,3469,6867321026,4337,5706551466,5723193526,5721161918,7924416706,6779314366,5705572538,13408,4325,7943225538,3901,5715001530,3393,4703199434,3849,7920230602,3889,4720890050,6846488770,3421,5719199934,5723259070,3561,5509419194,5789389002,4715782338]
def lb70 : Array Nat := #[8127291596990,5855459348678,5721166010,5715005610,7943164098,7785877654,5719199914,6713319618,7869698238,3837,5706551482,7943229634,5709766846,3745,5715001514,4720951490,3497,5719195818,5719195834,2741,4698943686,3737,3917,3417,3909,5714940098,3749,3769,5706612930,3865,6850683074,4698874058]
def lb71 : Array Nat := #[7865499834,4877,2557,4715774146,5713891526,7871860918,4009,5722210494,6578962622,6785609910,2777,6867390658,4468930,7869759674,3293,5710807242,3373,6860050626,4681,4909,4917,7861448890,2793,6780293290,4977,5719068858,5709758666,5639504074,5786664370346,4222,6863126722,3648]
def lb72 : Array Nat := #[5646848170,5789384898,5945,1792,5712904374,4881,7606446,5712904386,4885,5401,4329622,5722407106,5441,3773,3521,5793648838,5510598854,5715984578,7920238790,5705568454,4720963778,7602354,4965,5710741702,4981,3805,3097,3801,4989,5503123626,5715005630,3793]
def lb73 : Array Nat := #[7942181058,5013,5029,5716054210,3557,3765,6578962626,3761,3757,5033,6718427318,2745,5708718250,5301,1609,5289,7871795382,2749,1493,3861,5273,5157,5652152518,5794693322,5713965254,5229,5652160714,5221,5713957058,5571215546,4649586870,3709]
def lb74 : Array Nat := #[5718081734,5718016186,4720824514,569,6867259590,5369,5453,5714940094,5712916674,2729,5786664370362,3113,1889,5397,5574365354,2941,7606466,4376,5197,6717509826,5101,5859754381506,2765,7924429002,5704528042,4631826602,5269,2977,1617,4720820418,4722012354,4185]
def lb75 : Array Nat := #[5652160710,5145,5793517766,4045,4061,7932813506,4065,201,5937,6583226562,349,3753,3069,7790002330,5713586950294,5572403386,2641,5724373174,4329666,629,7869763774,4703133898,189,5721161898,5719068842,4157,449,1237,4013,4017,10392,8123197956286]
def lb76 : Array Nat := #[157,149,3009,4221,3021,5709770954,5855455150278,4811715260598,2785,5509294,5720248502,4217,4329626,2649,2365,5709697222,5855455154374,2657,2669,5793579202,7920234698,5786668568766,5713887426,7941140674,6846488774,2697,4109,3489,4125,5855459422406,4165,1541]
def lb77 : Array Nat := #[277,2997,3785,6245,4201,397,4401,3853,3616,3857,5093,5605,5617,5639577794,3845,373,3877,4530370,3897,3425,5629,3921,5929342083258,5859745992902,4225,4631765182,4534466,433,4933,4815943119030,3333,7544982]
def lb78 : Array Nat := #[5641,4816010158250,3057,7870746806,5786173634,5589,3841,4913,5721227454,5714936006,3677,3945,6016,3317,4259990,225,3965,4333,5859750187210,3973,5650976970,5761,7861448894,4241,261,2805,3925,7536834,5722341578,4811719385258,5714935978,5693]
def lb79 : Array Nat := #[1185,1265,5645664442,5721231530,321,5645668542,5722411210,4636016810,3941,5733,4589,5718159558,2381,2373,2781,3593,2537,5715001546,5705576650,7867596982,5793648834,4325574,4577,2129,3968,4569,5438181546,5413,2561,7865503934,5718020286,3581]
def lb80 : Array Nat := #[7924285634,5579608254,3573,5725,2585,2401,5718212810,1377,2397,4689,5152,5722353866,7866548406,2569,4693,5644751022,4460738,5790372034,5642453162,5509353642,2425,5572329642,4325570,3601,6846488778,5643702474,6868369602,4711518402,689,4641,5133,2969]
def lb81 : Array Nat := #[6357146,5723263162,4941,7920238786,5505202,3449,1405,4629,6650400962,2621,5438177450,5461,2073,3433,3169,3429,4409,4329,5722284218,7924433094,177,3413,4349,5718085830,5510598858,3409,5638258858,4361,4381,1605,5918734692534,3997]
def lb82 : Array Nat := #[3985,5714935998,3493,2473,329,3241,5789253826,6867259594,5705576646,4497,5941,3253,6868439234,5569,7544986,3385,5709770950,3485,361,3477,3473,3981,4561,3717,3141,5448,5713586950298,4777,3325,3905,4837,6647185590]
def lb83 : Array Nat := #[4797,5505220794,4259994,7924363462,5640552626,3605,2481,7667906,4699013318,4821,4765,4921,4925,7942111426,7924428994,3949,4391106,3345,7672002,2917,8123193761978,4699009226,5436014762,3309,4137,3369,2453,5709762762,4889,3629,2349,1833]
def lb84 : Array Nat := #[2837,3301,5576597694,2445,2840,5435953322,4635959482,4741,5859754389706,3913,4138,4703068358,6646202562,5717950634,3353,4953,5712838842,545,5918671777974,7924363466,5713756330,5794627782,2297,3781,7867601078,2369,5652152522,4949,5673,3173,4697,2409]
def lb85 : Array Nat := #[4761,3337,5713965258,5576663234,4749,4146,4721,3357,2465,2973,2901,613,4529,5855459344582,1241,2897,1245,3005,5706547398,5788883230906,5576528070,2329,7932739778,7931564234,5009,5572264130,265,2645,4720885962,5845661458582,2637,2633]
def lb86 : Array Nat := #[8122992365754,7724077250,2121,5859750183114,5855459344578,3049,4705,2069,3533,5791486150,5710811334,2677,5438243010,3461,2293,5665,5412,4613,5121,2625,4929,2693,3441,7871791286,7866552510,5445,2989,5722210490,4720894146,1865,5653,4833114595518]
def lb87 : Array Nat := #[1829,7858163914,3525,2541,1257,2629,1261,5575409850,2605,5709697226,5505224890,2601,2593,2085,7920095434,781,2577,5189,3789,2985,5715013826,2549,325,7552,5643763914,7943098566,5313,3680,4969,2609,4653,4502851778]
def lb88 : Array Nat := #[2701,2433,417,3185,2773,2769,7942045890,2757,997,1665,2753,5576523962,4417,5509415102,2857,3372,7943094466,4785,7928479938,5572399294,2801,5576462538,2721,5786664374458,4625,5714870466,4713,2809,4703191238,5901,3201,4077]
def lb89 : Array Nat := #[6646141118,1201,2285,4961,4720951494,2797,1037,4173,873,4632740034,4636938434,773,1897,7943098562,837,2833,5713887430,877,5642584254,5855450960074,865,3953,5472,2821,5785662005434,841,2321,1421,6578962630,941,2761,2841]
def lb90 : Array Nat := #[789,7942049986,933,2829,4081,7808,5712838838,7786922178,1885,5308570,5643632830,2289,7936999626,2937,205,6561966,5713952962,1001,4703060166,4493,4707385538,3617,5721161914,5249,1169,3621,2913,6650273974,5705498818,3265,2881,5037]
def lb91 : Array Nat := #[5705502922,533,4325578,5713952966,3349,5718085834,5713887434,7942115522,529,4395210,1813,8122996555966,5710876874,1193,2580,1385,557,4884801007814,2825,5576589514,2681,1936,5786668564670,2717,4665,5651042502,7858163910,6646210762,5681,2377,5561,673]
def lb92 : Array Nat := #[677,2545,2845,217,2725,5653008538,801,949,1817,1041,5722284222,1633,4707389634,5779042502,5706612938,5575344298,4809,3341,617,5710745802,3984,1949,2861,961,2853,2849,7940014274,5877,5855459344586,4753,5648941242,5712904390]
def lb93 : Array Nat := #[4997,4745,4757,4793,3625,5789384906,4737,7936872642,3645,3653,3657,4845,4849,4853,3661,4709,4733,4781,3589,6117,5722345666,4801,4609,5779046602,6848594114,5097,4025,4621,3577,5643571394,4813,3597]
def lb94 : Array Nat := #[4645,4649,4657,4669,5778899138,5709697218,4701,4717,4729,5713891522,7928549570,5571219646,3377,5069,3397,5643768002,5437,3505,3565,3613,3633,3637,3361,7928545482,5845661458586,5859754377418,5141,5325,5137,4649586858,3665,3669]
def lb95 : Array Nat := #[5177,5085,5005,4857,5893,7614658,4468926,4893,4897,4485,4945,4973,4985,5001,6796021930,4884805202122,10880,5021,5025,5045,5049,4993,5017,5041,5053,4345,2589,3233,7936807114,8472,4481,1925]
def lb96 : Array Nat := #[4301,4317,5927257448618,4341,4321,2581,4353,4365,4715778242,7928611010,7928611014,4389,6867398850,4385,4393,4397,5652168898,2345,2477,7940083906,7935758534,2925,2101,4141,4957,2517,4707324098,2313,6511792310,6566082,3969,3989]
def lb97 : Array Nat := #[4405,4834188337342,2485,2493,2505,2521,3381,1929,2565,5923100958906,4525,3549,4505,4521,3569,5575413950,5509419198,5859754377414,4553,4699009218,5923096764606,4517,3585,5722214590,4703125706,4703203522,4597,4541,4545,4557,4565,4601]
def lb98 : Array Nat := #[5712838858,3465,3445,7680194,5709824194,4209,4233,4249,4281,3457,4357,4369,5705568458,5089,4449,3501,4469,4473,3517,4489,5643763910,7940014282,3545,5233,7937007810,4057,7932813510,7932813514,4069,6001,6005,4880577405122]
def lb99 : Array Nat := #[4880577405126,4816081526970,5737,3809,4053,7937007814,7937007818,3829,3873,3957,5949,5961,4041,6009,6061,6065,4021,6713254070,5813,5817,5821,5825,4005,5849,5857,9104,5885,5957,5648879766,5645799614,5648945342,4029]
def lb100 : Array Nat := #[4033,5929,4037,5712969922,4811786559678,4880573210826,5712974018,12672,7585530038,4129,6229,5788879036606,6237,6579028170,4177,5652164802,4189,6233,4197,4699009222,6209,4205,5443758,4229,4699013314,4699013322,5638394042,4237,1825,3365,4253,5639442618]
def lb101 : Array Nat := #[6157,4073,6081,6085,4085,5793583306,6125,4884,6137,4105,4833118789818,6153,5805,7943098570,6169,6173,6177,5721231546,4117,4113,6241,4121,6205,7937003718,5349,5377,5385,5405,4257,5389,5409,7928611018]
def lb102 : Array Nat := #[5433,5449,7937003714,7928557762,2613,5381,5421,5469,5473,5715005626,5525,5533,3813,5529,4711579842,6717513922,5105,5165,5181,6650331322,5715988682,5225,5794697410,4468922,4834192531642,5776941258,7033215787194,4698874050,6713319626,3697,5321,3701]
def lb103 : Array Nat := #[3705,3713,5285,5317,3725,5721166014,3961,5716050114,5794627778,5689,5697,5701,5712908470,4649521334,5713,5749,5173,9032,5677,5237,5729,5741,5753,3977,7943233730,5715005642,5789,6790709430,5953,5797,5597,3821]
def lb104 : Array Nat := #[5645795514,5549,3825,7938904258,5573,6713319622,5577,5715988674,5585,5593,7940092098,5613,3869,5905,8996,3881,5609,5621,5657,4707254466,7934705858,4789,341,333,5927194534058,2389,4649517226,4001,2885,2877,2933,2873]
def lb105 : Array Nat := #[293,269,5651042498,1025,4645322934,245,5125,2341,3017,381,1705,2333,5169,2337,2981,1725,3817,7585595582,7928615110,4161,3105,3149,2953,2949,169,1901,209,4181,4549,4565696706,4169,7932805318]
def lb106 : Array Nat := #[1969,5649989826,7932805314,3197,165,5305,4230,5787422922,2305,7866548410,1845,237,6646202566,4719837378,5709762758,1861,5505220806,1841,1161,2309,3721,1877,4661,2209,5787357386,5722345670,4805,1489,2597,5576589498,3529,4884868178114]
def lb107 : Array Nat := #[5714874562,5713952970,3177,1501,5926317990078,3257,1497,1505,1513,377,1321,3993,1305,881,1369,1365,5859756478662,3929,1381,3537,6794907830,3541,1537,5277,5716054214,4698939594,1397,1401,1425,1437,409,3089]
def lb108 : Array Nat := #[1621,1629,441,437,1637,1645,3045,1677,7928615106,3033,1673,1681,389,3029,6867390662,1285,1545,1297,1553,3101,3109,3117,3121,4509,4193,2125,4932,1281,465,1625,1661,1669]
def lb109 : Array Nat := #[2153,3392,3269,2189,5719064766,4210,2169,5649928386,3277,2165,4937,2281,1729,2689,5853,5716062402,1033,5715071174,2141,2137,2469,2385,5715001534,2405,5718216902,337,6032,4501,2617,2705,6867325130,5575475390]
def lb110 : Array Nat := #[3181,3553,6646210758,6646210754,2429,3189,5785059522,553,3209,7943168194,2509,5537,5457,2533,3237,3001,4133,5281,2856,5643772106,2413,2417,1881,2065,4703191242,5715071178,3037,2529,2057,4513,1549,3041]
def lb111 : Array Nat := #[1913,2117,4769,5789384902,6713311434,2441,2449,2713,4703133890,5716971706,5714940090,2325,2317,5706678470,161,4049,5718216898,7928479942,153,5650972866,2105,6852784322,6795952298,2081,5855461445834,1641,2053,5153,5572333758,7940079814,5505286346,5417]
def lb112 : Array Nat := #[2301,3273,3013,5859746001094,4497473706,7937855690,5706617034,5855455228102,5704384710,2145,5788471490,7935819974,4261,8964,6345,5929337888958,5791617222,4631761078,8968,5570298050,6847545542,5643768006,3217,973,5775831238,4273,4265,6858801346,7943164106,6002356592842,7940997322,5704515782]
def lb113 : Array Nat := #[6002352398534,4245,7920160970,6002352398530,5710876870,7920095430,5707665606,737,1049,7941062854,1909,5793579206,4522186,6863130826,10824,3733,3693,5772685510,4089,3689,5129,2993,1361,5638467770,4712431814,5573513414,7867531454,5504245930,5772746946,5793583298,7936868550,5772746954]
def lb114 : Array Nat := #[5650981058,5646778566,5788340418,5720182982,6717513930,5859748090054,5706485958,6788681910,5651046594,7932747978,6846427338,5772746950,5645795518,3025,5639569602,945,4399286,6301,7868645562,7858225350,4498522282,5576663242,817,7920099526,5782048970,5724504258,3144,7937855682,6717505738,4650565802,5571150018,3609]
def lb115 : Array Nat := #[6780227766,5855459422402,97,2889,2905,8196011065546,2909,5927257444522,7935819970,4145,2961,6861177026,4430430398,2965,5793657026,7941062858,4717744326,3225,7942181066,5784207554,3249,3229,681,1229,5706551498,5782044866,5572399302,6780297398,301,5117,7033211592894,4717744330]
def lb116 : Array Nat := #[4573,5776941254,509,5579747498,7941066946,977,5576528074,501,7942045894,1457,709,5714874570,6849573058,6650396874,7932739782,2921,5933,5710876866,7940997318,2709,4269,7935758530,7942045898,6583288010,5638394058,5642584262,3193,7936872650,5639442634,6848524486,3213,3221]
def lb117 : Array Nat := #[2893,3085,3125,5985,4502847690,4635885738,5648949418,3161,5642662078,3165,6647185598,7920029894,5573382342,7785812118,7824,2737,4650635434,921,1933,3389,3073,5077,2733,8196220854474,5704450250,7932809418,6851739842,5113,5517,7932612806,3641,4712431810]
def lb118 : Array Nat := #[5859755360454,3245,5790367946,5913,5722341574,7932743882,6583288006,5714940106,5149,7932821706,5786664374474,7932821702,7931560130,5786308810,4716695746,1017,5653205190,3729,5790433478,4305,5772685514,5794693318,3129,7937921226,5573443778,5790437578,5308582,5572464838,5855451033802,8183403061446,2525,6002419515590]
def lb119 : Array Nat := #[5786304710,5782114506,3681,4149,5859750195402,5713961158,5786177738,845,1937,7932747970,5861977432258,5774848194,5576663238,749,4714598594,6329,5794562246,6113,5724442822,5709762754,7940018370,6713311426,7928484042,6851731650,2957,7939948746,5648810154,1449,4716626122,5505,6847537354,10592]
def lb120 : Array Nat := #[7938969798,1013,2929,7942111430,7941128390,5773725890,909,5794562242,2813,3673,6325,7942115530,4285,2817,5713961162,5575553214,5706485962,5793644742,5201,7791186122,3053,1453,4716630210,4714594498,7938969802,5792534722,5643768010,5713961154,489,8724,5706481862,6852788418]
def lb121 : Array Nat := #[5704384714,2789,5706617030,4718723266,5779042506,6845440194,3145,3153,5652021438,3261,5714870474,3157,5783228614,6784417974,7920029898,5786370246,5639573706,5793644746,6193,4565827782,5790564550,6277,5859754389698,5786374346,5576659146,6293,4631761066,5782175942,4453,4445,4433,4377]
def lb122 : Array Nat := #[4477,7936807106,5785125066,6855856322,8200301912266,5712446165162,5989,5993,5778833602,4373,4465,4461,5579604170,5580849350,6713315530,6717505734,8183407255754,5793644738,5705572550,5705507014,6002352398538,5923039084726,4309,5509484738,4297,4464810,5485,4289,5217,2097,1461,1957]
def lb123 : Array Nat := #[2421,6261,7936807110,4636016822,4413,6847475914,6868447426,5517486,6797066422,5241,4425,4429,4718792898,4640211114,4437,4441,7937003722,4293,7936868554,6041,7937921222,5790433482,4841,4829,4677,4833,5793579210,5794627786,7936872646,4825,5521,4649582774]
def lb124 : Array Nat := #[6860128450,4817,5718081738,5909,4869,4865,5793,4649586878,5718999230,7941132486,7941132482,6285,5572468938,5714940102,4649521322,6850683082,6850683078,5109,4901,5643702466,5708722346,7920234694,7941071046,12896,5790372038,6109,5724442818,5724442826,6309,5640622282,4581,4884801007810]
def lb125 : Array Nat := #[4537,5712842946,7941001410,5793513674,7936803018,5720047802,6002356592838,5779046594,4720959682,5794566338,5794562250,6333,5508374682,5643571398,5639373002,5706481866,4637,5572329674,5576659138,4648472746,4773,5794566346,2157,2149,6297,4593,6782451894,577,549,2061,1853,2089]
def lb126 : Array Nat := #[7920165066,7941001418,5855461445830,6650134714,2033,2025,2249,2049,5504041130,657,2041,2257,2245,2241,5712509010090,2021,2237,2221,2217,2205,2201,2197,5572329666,4242,1977,4703207618,1965,1961,1973,1917,6846427334,1905]
def lb127 : Array Nat := #[1981,4234,5855459422410,1849,4218,1777,1765,5651046598,2161,1997,7936876746,2009,2001,2005,221,2013,1873,4649582778,1953,1985,5565,5789393090,1993,7936876742,5706678474,6867189954,5541,8191980413130,7939952838,5,41,2489]
def lb128 : Array Nat := #[5789393094,1021,5786668564678,5897,5784215750,6863130822,4649582762,2865,1517,7932608714,2393,2357,7933657286,4644409514,2437,4421,12608,5717950654,6053,5723324614,4617,2501,2497,5712974022,5715923142,7724011718,2269,5653074090,5785129162,4569891014,6849503434,5927194460330]
def lb129 : Array Nat := #[6121,6851600586,2273,5789319370,2261,2229,5788344518,2193,2185,2181,2173,4905,985,4391066,2045,6849568966,2361,1941,5652156618,6788743350,6847537346,1,7933657282,2353,2836,1469,2457,5973,5861977432266,5861977432262,8191930081482,5981]
def lb130 : Array Nat := #[5965,5785329866,5785329862,5977,6013,5969,4468906,5857678270666,5857678270662,5857678270658,6001425457354,6001425457350,6037,6093,6073,5997,5921,5917,5841,5837,5829,6281,6033,6029,6025,5789524170,5789524166,6021,6017,5721,7870742710,5575413910]
def lb131 : Array Nat := #[5715988678,5855461441730,5777,5769,5745,5721227446,5648941246,5717,5724381370,5705,7941136586,7941136582,7941136578,5765,5648879770,5781,5785,5801,5809,5833,5845,5979002708162,5859756478666,5575413914,5645799610,5648945338,5889,5776941250,5925,5859754389702,6269,7928627398]
def lb132 : Array Nat := #[7536790,7920238794,4703207622,4703207626,7937011914,7937011910,7928623306,7928627402,7536794,5509,6253,6249,6225,6217,6213,4533,6141,6133,6049,5773,5661,5205,5057,4673,6197,4457,3685,3281,3077,2685,6341,6337]
def lb133 : Array Nat := #[5649858714,6189,4703137990,7868715190,5649858710,5717102774,6165,4703137994,6145,6201,6129,6101,6089,6077,6069,6057,6105,5757,6221,5718159554,4880510234818,5722353858,5722353862,5793657030,5793657034,7941140678,7941140682,6496406,6496410,6149,6161,6181]
def lb134 : Array Nat := #[6185,5245,6651383994,6717513926,5715005638,5293,5855460458698,7942176970,5257,5253,8200444518598,5794697414,6848590018,6002486620362,5786304714,5786308806,5786308802,5720182986,6257,5705572554,3592,3600,5927266881718,5705507018,5357,7928557766,5345,5720314050,5337,5333,5265,5261]
def lb135 : Array Nat := #[5213,5209,5719195850,4434628778,5643772098,4464822,7928549574,6561970,6847537350,5638398154,5786664378570,4434628794,5643772102,5644685506,8191930081478,5640556746,8196220854466,5065,6265,5720047806,5481,5639577802,5571285178,7866482874,7932739786,5193,4522182,5061,5073,8196220854470,5782114502,5782110410]
def lb136 : Array Nat := #[5718159562,5855453057226,5707600074,5782306566334,4538562,7941071042,5645,5637,5793587402,5793587394,5653147818,5625,6045,4605,7870816426,5713895622,5713895618,8200377409738,8200377409734,8200377409730,5581,4880434737350,5793652938,5793652934,5793652930,5646856374,8200444518594,7924359362,7924359366,5685,4880367628490,4880434798790]
def lb137 : Array Nat := #[5716967614,5649,5633,5601,5557,5553,4718854338,5429,5425,5361,7928557770,5353,5341,5501,5497,5579747510,5489,5517490,6792941750,6001425457346,6869496002,4716691654,5465,1749,5493,5782175946,5786370250,5790564554,5647958218,5513,5545,4703068362]
def lb138 : Array Nat := #[7920099522,7924293834,8200444518602,4861,5329,5789393098,4880367689930,5652025530,605,653,5720244410,1333,645,6650331338,5652156614,665,1221,6635714,1473,1477,5785657811134,5653135546,685,697,565,5650981066,637,7941066954,517,777,537,541]
def lb139 : Array Nat := #[561,701,581,1373,89,593,1805,7924220098,2844,5669,145,8196275380422,785,793,5779046598,797,821,825,5707731146,829,4434493626,1697,5507453122,833,6097,849,5400,765,4633,745,5855459348674,5782180042]
def lb140 : Array Nat := #[669,649,633,761,7943229642,6317,757,733,725,705,769,5653008534,5712777414,109,5646713030,1009,621,1593,729,5782110406,4498718922,1857,1233,3509,1353,53,1089,249,1797,609,5713965250,3904]
def lb141 : Array Nat := #[1441,7939948738,133,137,521,5185,1601,5707731142,7937851594,141,6305,317,5728,1349,953,493,1165,497,7568,4992,641,5477,65,505,309,129,4884872372426,6868308162,313,853,5718999226,353]
def lb142 : Array Nat := #[5777850562,281,3424,10016,473,425,405,481,457,965,741,4434493610,957,1209,1137,6579880118,1145,1157,7941132490,1177,1189,2213,1117,1217,1253,1249,3061,181,7798325398,5783228618,1181,1121]
def lb143 : Array Nat := #[1125,1133,5794697418,5859756478658,1153,1173,6855786690,4497408170,4214,1197,1213,1793,33,1101,1109,7941071050,7937011906,5869,7936803014,2665,5793513666,5575475386,7791116486,5720248510,5789319366,2553,6650265790,2653,5572264134,2661,2673,7684290]
def lb144 : Array Nat := #[1113,7932612810,5873,5785125062,3093,5713825994,5713821894,8200306106570,8200301912262,5576655050,5865,5646717130,3065,5509546186,9792,6646075578,7785812122,869,5716054218,885,901,4238,917,421,5576528022,861,925,105,5790568642,61,5790568650,5790568646]
def lb145 : Array Nat := #[937,7941128386,385,7942181062,5775831242,889,893,897,1341,989,4391062,905,7941128394,913,805,5503254722,809,813,5714870470,993,81,4888,1029,753,1045,6646141126,1061,1073,1077,1085,1093,5786173638]
def lb146 : Array Nat := #[1097,3649,1105,5713821898,1069,5508374678,4396,1057,1053,2177,93,5652160706,1005,8196279574730,85,45,5156,69,981,453,1293,6851666118,1277,1269,477,469,5983293481154,461,1301,7866552502,429,413]
def lb147 : Array Nat := #[625,401,2233,3081,6631618,1393,2944,1337,1329,1313,1289,6002356592834,6862995650,5705564354,1273,1345,6778196150,5579743402,5793587398,5786672758982,1309,2225,357,1869,285,5576659142,197,3596,257,241,2113,229]
def lb148 : Array Nat := #[5927258489018,5509480650,213,5638328522,193,5784273090,6583025846,7871865002,1785,573,5790433474,1945,4313,7936737474,5161,693,365,5452,5639577798,4703203530,393,1649,1721,4130,1769,1761,5705367746,1753,7868649662,1757,1733,1773]
def lb149 : Array Nat := #[1717,1693,1689,1657,7928615114,1653,5782114498,1509,1737,1713,1709,1701,4718727362,1561,1557,1533,1597,5720178882,1485,1481,5782302372026,6650405066,1789,1781,1357,1529,1521,1525,6646988990,7939948742,1445,1429]
def lb150 : Array Nat := #[1413,7786922174,1465,1433,5714874566,1417,5643632838,1389,5792469190,7932805322,1569,4896,1565,1573,4435677354,6849634498,1581,2017,5794631882,1613,7924351170,5926322184378,1685,1585,1589,10048,525,1225,21,5794566342,7940079810,7932608706]
def lb151 : Array Nat := #[2037,7924363458,2945,5782044874,25,29,1205,37,5572468934,5718081730,4430299326,1577,1065,713,57,13,969,289,7932608710,9504,49,4648534186,7936876738,1989,5706678466,9,2253,5861,369,1141,5789323466,1409]
def lb152 : Array Nat := #[4585,7920169158,7858290890,117,721,5576655046,5309,7935819978,7920169162,121,125,6289,5792596162,5653205194,17,585,5710741686,5713895626,1741,1745,6511857850,7724077254,513,1149,6845378754,101,5575553194,2109,6321,5793513670,6313,7943229638]
def lb153 : Array Nat := #[273,6273,7798530238,6847541442,1081,185,1129,7939952834,345,5297,857,77,2093,6357158,173,7920169154,113,2277,1921,297,4277,5642453186,5639504070,2265,6349,5859754377410,485,233,5392,305,3205,5709]
def lb154 : Array Nat := #[5705437386,4873,1317,5505220802,253,2513,5571358906,5724381374,2029,5881,1325,5576528026,929,601,4716691658,5704523946,5705502918,1801,589,661,445,1809,597,6864318658,6847541450,7943164102,1821,717,73,7936999622,5706617014]
def labelsGet (i : Nat) : Option Nat :=
 (if i<1312 then (if i<224 then (if i<76 then (if i<36 then (if i<16 then (if i<8 then (if i<4 then lb0[i]? else lb1[i-4]?) else (if i<12 then lb2[i-8]? else lb3[i-12]?)) else (if i<24 then (if i<20 then lb4[i-16]? else lb5[i-20]?) else (if i<28 then lb6[i-24]? else (if i<32 then lb7[i-28]? else lb8[i-32]?)))) else (if i<56 then (if i<44 then (if i<40 then lb9[i-36]? else lb10[i-40]?) else (if i<48 then lb11[i-44]? else (if i<52 then lb12[i-48]? else lb13[i-52]?))) else (if i<64 then (if i<60 then lb14[i-56]? else lb15[i-60]?) else (if i<68 then lb16[i-64]? else (if i<72 then lb17[i-68]? else lb18[i-72]?))))) else (if i<112 then (if i<92 then (if i<84 then (if i<80 then lb19[i-76]? else lb20[i-80]?) else (if i<88 then lb21[i-84]? else lb22[i-88]?)) else (if i<100 then (if i<96 then lb23[i-92]? else lb24[i-96]?) else (if i<104 then lb25[i-100]? else (if i<108 then lb26[i-104]? else lb27[i-108]?)))) else (if i<144 then (if i<120 then (if i<116 then lb28[i-112]? else lb29[i-116]?) else (if i<124 then lb30[i-120]? else (if i<128 then lb31[i-124]? else lb32[i-128]?))) else (if i<176 then (if i<160 then lb33[i-144]? else lb34[i-160]?) else (if i<192 then lb35[i-176]? else (if i<208 then lb36[i-192]? else lb37[i-208]?)))))) else (if i<672 then (if i<368 then (if i<288 then (if i<256 then (if i<240 then lb38[i-224]? else lb39[i-240]?) else (if i<272 then lb40[i-256]? else lb41[i-272]?)) else (if i<320 then (if i<304 then lb42[i-288]? else lb43[i-304]?) else (if i<336 then lb44[i-320]? else (if i<352 then lb45[i-336]? else lb46[i-352]?)))) else (if i<512 then (if i<416 then (if i<384 then lb47[i-368]? else lb48[i-384]?) else (if i<448 then lb49[i-416]? else (if i<480 then lb50[i-448]? else lb51[i-480]?))) else (if i<576 then (if i<544 then lb52[i-512]? else lb53[i-544]?) else (if i<608 then lb54[i-576]? else (if i<640 then lb55[i-608]? else lb56[i-640]?))))) else (if i<992 then (if i<832 then (if i<736 then (if i<704 then lb57[i-672]? else lb58[i-704]?) else (if i<768 then lb59[i-736]? else (if i<800 then lb60[i-768]? else lb61[i-800]?))) else (if i<896 then (if i<864 then lb62[i-832]? else lb63[i-864]?) else (if i<928 then lb64[i-896]? else (if i<960 then lb65[i-928]? else lb66[i-960]?)))) else (if i<1152 then (if i<1056 then (if i<1024 then lb67[i-992]? else lb68[i-1024]?) else (if i<1088 then lb69[i-1056]? else (if i<1120 then lb70[i-1088]? else lb71[i-1120]?))) else (if i<1216 then (if i<1184 then lb72[i-1152]? else lb73[i-1184]?) else (if i<1248 then lb74[i-1216]? else (if i<1280 then lb75[i-1248]? else lb76[i-1280]?))))))) else (if i<2560 then (if i<1920 then (if i<1600 then (if i<1440 then (if i<1376 then (if i<1344 then lb77[i-1312]? else lb78[i-1344]?) else (if i<1408 then lb79[i-1376]? else lb80[i-1408]?)) else (if i<1504 then (if i<1472 then lb81[i-1440]? else lb82[i-1472]?) else (if i<1536 then lb83[i-1504]? else (if i<1568 then lb84[i-1536]? else lb85[i-1568]?)))) else (if i<1760 then (if i<1664 then (if i<1632 then lb86[i-1600]? else lb87[i-1632]?) else (if i<1696 then lb88[i-1664]? else (if i<1728 then lb89[i-1696]? else lb90[i-1728]?))) else (if i<1824 then (if i<1792 then lb91[i-1760]? else lb92[i-1792]?) else (if i<1856 then lb93[i-1824]? else (if i<1888 then lb94[i-1856]? else lb95[i-1888]?))))) else (if i<2240 then (if i<2080 then (if i<1984 then (if i<1952 then lb96[i-1920]? else lb97[i-1952]?) else (if i<2016 then lb98[i-1984]? else (if i<2048 then lb99[i-2016]? else lb100[i-2048]?))) else (if i<2144 then (if i<2112 then lb101[i-2080]? else lb102[i-2112]?) else (if i<2176 then lb103[i-2144]? else (if i<2208 then lb104[i-2176]? else lb105[i-2208]?)))) else (if i<2400 then (if i<2304 then (if i<2272 then lb106[i-2240]? else lb107[i-2272]?) else (if i<2336 then lb108[i-2304]? else (if i<2368 then lb109[i-2336]? else lb110[i-2368]?))) else (if i<2464 then (if i<2432 then lb111[i-2400]? else lb112[i-2432]?) else (if i<2496 then lb113[i-2464]? else (if i<2528 then lb114[i-2496]? else lb115[i-2528]?)))))) else (if i<3168 then (if i<2848 then (if i<2688 then (if i<2624 then (if i<2592 then lb116[i-2560]? else lb117[i-2592]?) else (if i<2656 then lb118[i-2624]? else lb119[i-2656]?)) else (if i<2752 then (if i<2720 then lb120[i-2688]? else lb121[i-2720]?) else (if i<2784 then lb122[i-2752]? else (if i<2816 then lb123[i-2784]? else lb124[i-2816]?)))) else (if i<3008 then (if i<2912 then (if i<2880 then lb125[i-2848]? else lb126[i-2880]?) else (if i<2944 then lb127[i-2912]? else (if i<2976 then lb128[i-2944]? else lb129[i-2976]?))) else (if i<3072 then (if i<3040 then lb130[i-3008]? else lb131[i-3040]?) else (if i<3104 then lb132[i-3072]? else (if i<3136 then lb133[i-3104]? else lb134[i-3136]?))))) else (if i<3488 then (if i<3328 then (if i<3232 then (if i<3200 then lb135[i-3168]? else lb136[i-3200]?) else (if i<3264 then lb137[i-3232]? else (if i<3296 then lb138[i-3264]? else lb139[i-3296]?))) else (if i<3392 then (if i<3360 then lb140[i-3328]? else lb141[i-3360]?) else (if i<3424 then lb142[i-3392]? else (if i<3456 then lb143[i-3424]? else lb144[i-3456]?)))) else (if i<3648 then (if i<3552 then (if i<3520 then lb145[i-3488]? else lb146[i-3520]?) else (if i<3584 then lb147[i-3552]? else (if i<3616 then lb148[i-3584]? else lb149[i-3616]?))) else (if i<3712 then (if i<3680 then lb150[i-3648]? else lb151[i-3680]?) else (if i<3744 then lb152[i-3712]? else (if i<3776 then lb153[i-3744]? else lb154[i-3776]?))))))))
def labelAt (i : Nat) : Nat := (labelsGet i).getD 0
def vb0 : Array View := #[⟨w 593,⟨1,by decide⟩,w 742,q [256,381,320],3,0xb0df0b34147⟩,
⟨w 682,⟨0,by decide⟩,w 589,q [194,302,250],3,0xad5ffae6853⟩,
⟨w 555,⟨0,by decide⟩,w 761,q [248,172,402],3,0xdd1f0b24705⟩,
⟨w 136,⟨1,by decide⟩,w 773,q [194,172,367],3,0x1b8fe166853⟩]
def vb1 : Array View := #[⟨w 564,⟨2,by decide⟩,w 800,q [369,268,249],3,0xde6f03341a7⟩,
⟨w 759,⟨0,by decide⟩,w 497,q [178,277,388],3,0xdb4ffae685b⟩,
⟨w 458,⟨0,by decide⟩,w 787,q [383,175,263],3,0xdbcf0325709⟩,
⟨w 135,⟨2,by decide⟩,w 801,q [178,175,322],3,0x1b7be06685b⟩]
def vb2 : Array View := #[⟨w 597,⟨4,by decide⟩,w 734,q [279,398,264],3,0x1989e060b031df⟩,
⟨w 785,⟨0,by decide⟩,w 599,q [400,200,306],3,0x1b7ffc613b781b⟩,
⟨w 753,⟨2,by decide⟩,w 756,q [297,200,395],3,0x15adfc610cf8d3⟩,
⟨w 685,⟨0,by decide⟩,w 708,q [266,284,197],3,0x693f85d0266f⟩]
def vb3 : Array View := #[⟨w 683,⟨1,by decide⟩,w 763,q [338,387,197],3,0x1b99fc6ab0305f⟩,
⟨w 754,⟨4,by decide⟩,w 795,q [377,291,228],3,0xc71f0305883⟩,
⟨w 794,⟨0,by decide⟩,w 602,q [295,181,316],3,0x6e3785923823⟩,
⟨w 789,⟨0,by decide⟩,w 585,q [385,185,265],3,0xcf5f0325719⟩]
def vb4 : Array View := #[⟨w 469,⟨4,by decide⟩,w 769,q [181,185,269],3,0xc8ef03058bb⟩,
⟨w 739,⟨0,by decide⟩,w 745,q [391,193,139],3,0x34a7e22823⟩,
⟨w 741,⟨1,by decide⟩,w 686,q [372,300,139],3,0x71a7c994c417⟩,
⟨w 735,⟨16,by decide⟩,w 743,q [382,333,139],3,0x701fbd98c0e7⟩]
def vb5 : Array View := #[⟨w 727,⟨4,by decide⟩,w 484,q [328,193,286],3,0x6867c461c037⟩,
⟨w 797,⟨0,by decide⟩,w 755,q [351,247,253],3,0xd26f028f94c017⟩,
⟨w 776,⟨0,by decide⟩,w 786,q [242,319,243],3,0x1879f26046f823⟩,
⟨w 732,⟨0,by decide⟩,w 710,q [313,389,311],3,0x6917d17558bb⟩]
def vb6 : Array View := #[⟨w 701,⟨16,by decide⟩,w 607,q [403,270,336],3,0x1275ef6630242f⟩,
⟨w 778,⟨0,by decide⟩,w 798,q [287,202,132],3,0x6f8fd4919⟩,
⟨w 752,⟨2,by decide⟩,w 804,q [278,280,132],3,0x679fe596c177⟩,
⟨w 489,⟨8,by decide⟩,w 772,q [374,366,132],3,0x632fb592c0d7⟩]
def vb7 : Array View := #[⟨w 802,⟨4,by decide⟩,w 612,q [361,202,404],3,0xe08fa8db8bb⟩,
⟨w 476,⟨0,by decide⟩,w 723,q [394,368,393],3,0xddbf07b796c017⟩,
⟨w 777,⟨0,by decide⟩,w 600,q [276,299,255],3,0x3787f2c0d0f19⟩,
⟨w 603,⟨8,by decide⟩,w 436,q [376,334,363],3,0x1bc5ed64b0259f⟩]
def vb8 : Array View := #[⟨w 505,⟨0,by decide⟩,w 793,q [384,275,332],3,0x3247ea3b4c037⟩,
⟨w 608,⟨0,by decide⟩,w 746,q [373,290,257],3,0xc7af0b8f92c1e7⟩,
⟨w 751,⟨0,by decide⟩,w 775,q [285,399,323],3,0x31efdac104f19⟩,
⟨w 524,⟨0,by decide⟩,w 747,q [282,281,251],3,0x1903ec60bcf873⟩]
def vb9 : Array View := #[⟨w 428,⟨0,by decide⟩,w 748,q [273,371,312],3,0x1885ef61877823⟩,
⟨w 694,⟨0,by decide⟩,w 615,q [49,51,46,50],6,0x641f85923828023⟩,
⟨w 554,⟨0,by decide⟩,w 556,q [52,45,48,47],6,0x9f4f0325709019⟩,
⟨w 696,⟨4,by decide⟩,w 558,q [199,171,198,272],4,0x4aff8182c0087c01b7⟩]
def vb10 : Array View := #[⟨w 762,⟨4,by decide⟩,w 537,q [183,168,318,186],4,0x6f778182c1870004af⟩,
⟨w 562,⟨1,by decide⟩,w 768,q [274,170,173,192],4,0xdb2f0cee305015⟩,
⟨w 779,⟨0,by decide⟩,w 501,q [13,12,32,31,25],7,0x6317d510500900019⟩,
⟨w 700,⟨8,by decide⟩,w 559,q [65,56,61,66,26],6,0x7127b5a202012c0000d7⟩]
def vb11 : Array View := #[⟨w 703,⟨16,by decide⟩,w 766,q [55,63,62,64,27],6,0x31cbea7b066018c0000e7⟩,
⟨w 709,⟨0,by decide⟩,w 563,q [24,23,33,57,58],7,0x18dde060b0d00500009⟩,
⟨w 591,⟨0,by decide⟩,w 684,q [29,9,72,67,26],7,0x18e1e060b0d00900019⟩,
⟨w 517,⟨0,by decide⟩,w 565,q [8,30,71,68,27],7,0x1855e060b0d00500019⟩]
def vb12 : Array View := #[⟨w 493,⟨0,by decide⟩,w 783,q [19,18,42,20,21,22],8,0x63a7d510100500009000000019⟩,
⟨w 706,⟨0,by decide⟩,w 567,q [28,1,40,34,41,36],8,0xdb8f0344340140002d8000000023⟩,
⟨w 543,⟨0,by decide⟩,w 711,q [28,0,39,38,37,35],8,0x1c13e16a86805300009000000019⟩,
⟨w 725,⟨0,by decide⟩,w 609,q [0,1,5,3,4,2],10,0x1c21e060b0d00500009000000019⟩]
def viewsGet (i : Nat) : Option View :=
 (if i<24 then (if i<12 then (if i<4 then vb0[i]? else (if i<8 then vb1[i-4]? else vb2[i-8]?)) else (if i<16 then vb3[i-12]? else (if i<20 then vb4[i-16]? else vb5[i-20]?))) else (if i<36 then (if i<28 then vb6[i-24]? else (if i<32 then vb7[i-28]? else vb8[i-32]?)) else (if i<44 then (if i<40 then vb9[i-36]? else vb10[i-40]?) else (if i<48 then vb11[i-44]? else vb12[i-48]?))))
def nb0 : Array Node := #[n 0 3 [256,381,320] 0x696384a38258ed1470b1478ac74451c2cb1e268584166c41,
n 1 3 [194,302,250] 0x6ba15305d694feb94c0a3fd0147ca7f5dd028f9bf5c2fae68147c1,
n 2 3 [248,172,402] 0x48eaba2e551755a47142c58d5a2285aae248e1745c1648f1517,
n 3 3 [194,172,367] 0x6aaf8d4dc6ab694c2ca72756932985aae4cd0be3059b26e3,
n 4 3 [369,268,249] 0x69b3999a7199b3b469c0c69ead9d51a703367a9a06660336a33,
n 5 3 [178,277,388] 0x686ccd6c661b696feb96c1ede3607b796feb86c1ede6fd7337d7341ede33,
n 6 3 [383,175,263] 0x4aed3a8e954769a57240c9ae9aa481b4ea4ae0751c064af5547,
n 7 3 [178,175,322] 0x6b4c03ad803b4da5b032de5e9b2cb606d3cb340c0380cdcb007,
n 8 3 [279,398,264] 0xb0d7fdec63be7b0d7fc2c31df030c77dac6bfe6b0c77c0c35ff6b0581bd80c16d67b,
n 9 3 [400,200,306] 0x13b792c2e3e360b8f92c4ede1be30d99a58cc37c64b3309dbf8c2e3ee309dbccc171f,
n 10 3 [297,200,395] 0x10cf92c473fa611cf92c433ed3e3698074b00769f192c038433fc6239f718433e01c239f,
n 11 3 [266,284,197] 0xe82f3ec6266f3182f3fd099bc213378070bcf80384cde105e7c03ba16305d00e63,
n 12 3 [338,387,197] 0xab0d4bd8c60be630d4beac305fe30c17c038d4bc01c305fe30d4bc03aaf8d8dc6ab00e63,
n 13 3 [377,291,228] 0xb6da1c190db6168303419ded8ed0606db3b0581a180c167643,
n 14 3 [295,181,316] 0x48ebb008f918023ebb48e230b11a1dd90c4616bb432470b008f82c91d0c011f,
n 15 3 [385,185,265] 0x4ae06e013fc8027e06e95d90364ec1b8ed9030373b25703009f80c95cec013f]
def nb1 : Array Node := #[n 16 3 [181,185,269] 0xb03710f7610e06e16bb035d87706e0eebb030370ee0b0310e0305877087,
n 17 3 [391,193,139] 0x29ce2c8d1673288e22343732188e273431631688a868b,
n 18 3 [372,300,139] 0x53005be2e0ba2c016f53417934174300b790d05e4c016f4329c9c5a4ca6868b,
n 19 3 [382,333,139] 0x631d78b1ce8b1d7630e77b0e7433ae430e77b1d74331bdc59ecc6868b,
n 20 3 [328,193,286] 0x30e73001f837000fce661c0de206e21dcc21c0de27310e30f1001fa230e21c003f,
n 21 3 [351,247,253] 0x5339c5817459cd4c05c0a3e02e1aff7306bfc05c0a3e730d7f94c0a3f16028f94c35fe8b,
n 22 3 [242,319,243] 0x46f8f3865fc8c197f1e7046f88e4c468679c8623931e7430237e4c32fe930237d0c197f,
n 23 3 [313,389,311] 0xab39c5dda2ce756bba2ebb008fb98023ebba2e73008faae8bc5a8baac023e8b,
n 24 3 [403,270,336] 0x630d2be43890bd21c34af63090bdec242f10e34af087090bdec34af10e637b90e7b31887487,
n 25 3 [287,202,132] 0x4b0e6f29b61a59ab277863b66ac33b26b36a92769b,
n 26 3 [278,280,132] 0x5b0067e6cbba6c019f5b177cb1773b00cf8ec5df2c019f3b2de5cdb2cb6769b,
n 27 3 [374,366,132] 0x4b008be6c6ba6c022f4b0d76b0d73b01178ec35dac022f3b25b5cd9ac96769b,
n 28 3 [361,202,404] 0x36ec3fef76feec336ebbaaec3be183baeeac30ee36f5feea8db8777f7,
n 29 3 [394,368,393] 0x5b61cd8174db0d6c05c1ede02e1affc306bfc05c1edec30d7f96c1edf3607b796c35fe9b,
n 30 3 [276,299,255] 0x68790b8633f20c6790b8343d9cb64ed0b8ed9cb2173b0343f2c319ecb0343cec18cf,
n 31 3 [376,334,363] 0x4b0e17e638967d31c385f4b0967dac259f0ee385f0770967dac385f0ee4b6b98e6b258774c7]
def nb2 : Array Node := #[n 32 3 [384,275,332] 0xd361cd8374db0f4c0dea381b804ff0c013f037a8ec3009fb4ea3cdaa3b4c027e9b,
n 33 3 [373,290,257] 0x4b61cd9e74db0d2c79c2e3e3ce197fc3065fc79c2e3ec30cbf92c2e3f360b8f92c32fe9b,
n 34 3 [285,399,323] 0x8279cb876ff20edf9cb8413d96b64edcb8ed96b3973b0413dac3b7e6b0413cec1dbf,
n 35 3 [282,281,251] 0xbcf90b8633dcc18cf2170bcf9cd8ce71685d1673632178b05e7d8c319e6305e7e2c18cf,
n 36 3 [273,371,312] 0x18779cb876fc8c1dbf397187788dec4686e5c86237b397430c3bdec3b7e7b0c3bd0c1dbf,
n 37 3 [119,104,116,50] 0x24723bb48e1776461691c176664df918ad7d23856bf01c2c2b5fb3,
n 37 4 [51,119,46,104,50] 0x2eec8c2ca46e6555c5cc8e2168801de8803bd2391dda470b247b348e522cfa47517,
n 37 3 [119,46,128,126] 0x12382eccaab48f56285a8ba4788e885c471343ca09cf,
n 37 4 [51,119,46,50,128] 0x1775628595165442d11c8711cb165430b247b348e46458f2472d5a47517,
n 37 4 [49,119,46,116,50] 0x48e477691eac8dceac5a2ee64745d23a8b801dea2e00ef0bbb230b48e0b80e32379167c2d1,
n 37 4 [49,119,46,50,126] 0x1195562a2caa2e91d11c011f88e58b28047d2382e0393ebe458f05d5942d1,
n 37 3 [604,49,51,46] 0x91d45d2385a21691c1712915bca230ee91c8c2c1fde160fef,
n 37 4 [49,51,46,719,50] 0x46e06f2388e523732a2d2391dda47008f923a8ba470bbb230b4305a21691c171,
n 37 4 [717,49,51,46,50] 0x22b7a2c8d2391dd923a8ba470bbb2305a21691c171237323731523d1748f45c2e2171,
n 37 3 [716,49,51,50] 0x2470047d238590c2d2382c33948ade462883bd23942c3385867,
n 37 4 [49,51,46,50,715] 0xe6dfdf1401de545968b9238023e48e5ab48f10590c175650b48e0b43]
def nb3 : Array Node := #[n 37 4 [443,49,51,46,50] 0x2a2ca91c011f2472d5a470b2182eaca1691c1686232c5962d45d238047d10b43,
n 37 5 [49,51,119,46,50] 0x539c591a2ce6511c4711b573ce644ef11c4739803bc5659fa2ca19e2803bd1691d7659a043d7691c8c91d5659a073d5691c504070b11901d18de230bbb058a40746578a16ab00b30407,
n 37 3 [51,104,128,114] 0x2a200ef55962382e311d23a8ba47a2e48f12687923fb7,
n 37 4 [51,46,104,50,128] 0x1760b8a2390e23c450077948c87fe555d172478a470047d238047c91d0d23a8ba47,
n 37 4 [49,51,104,116,50] 0x148eecb57764756555d9d1723bba2e48f56a2f671bb23895180e0b0ad7c8b3f1,
n 37 4 [722,49,51,46,50] 0x148dcca1dc011f23083beaca1776460b442c0c17123bb23bb2d596ac91e21710b,
n 37 4 [49,51,104,50,114] 0x46ab2a23a2e23a475172470047d238047c91c023e5460382c1e43ff882d23d1748f1,
n 37 3 [557,49,46,50] 0x15165032180d10348e1dc8c91c41de548f124703,
n 37 4 [49,51,46,50,698] 0xbbab151655637923d9a470047c91d45d2385a243895121d1748f1,
n 37 4 [412,49,51,46,50] 0xa8b2a470047c91d45d23c48712a243a2e91e22355962d238047d238047c17143,
n 37 5 [49,51,46,104,50] 0x44711b55fd764a7f11c475d94e6003bccb7e73288c101d23aec023e46008faed2388c023ed5af008fa47b32472867a47008facc003bcaa2e812fa2e91c5888c80e626f11c5760000ef04078923901d195e48f1517,
n 37 4 [49,51,46,128,126] 0x235dd995565ab16ac91eec011fb3ab2d5948c8701c165ab2d58139e458f43,
n 37 4 [765,49,51,46,50] 0xa8b2d1723bba2e20ef51728590c175650b0305d1723bb23bb2d596ac91d1430b,
n 37 4 [49,51,46,128,114] 0x5d91803bc57345803bd23a8ba47a2e48f45d23a8ba472321c0705bdb90ffc8745d23d17,
n 37 4 [733,49,51,46,50] 0x5591b9d5a470047c91d45d23c48710ce8d5a47a2e91e2bb23731523d1748f45c16871,
n 37 5 [49,51,46,50,128] 0x80f56c73fab2803bc5253f96ac00ef111c8d167fdf8b288e8bb557e8ba47b32472277a47a2eb3111c8c011f411f8047d2391923aae8b9545d5691c50088e080e862901cc4de2a1d590c91c80e8c6f24743517]
def nb4 : Array Node := #[n 37 4 [713,49,51,46,50] 0x523732a4723bb24751748e0fef21dd83396ac0691e8bdd91dd91d596acb45d23d1748e0b,
n 37 3 [49,116,126,114] 0xab51700778b5711c91e8bc470b442e20b89343c1616df,
n 37 4 [49,46,116,50,126] 0x4648f45d11c011f88f45d5600efabbb2587d58b105a2430b430590d10b,
n 37 4 [49,51,116,50,114] 0x2316ad11d1711ead45eccdcbf2587d172470b4416430b430590c171,
n 37 3 [411,51,46,50] 0xce8b0ce06008f80d45c0c2c860b442e20b03,
n 37 4 [49,51,46,50,435] 0x232aad175691d45c011fa2f56a2e011f6fc782e038590c16885c4171,
n 37 4 [712,49,51,46,50] 0xab45d5d170047e8bd5a8b8047c2c860b442e20b8aec5ab8b247a2e011f0b430b43,
n 37 5 [49,51,46,116,50] 0x223aed933e2323c7aee2388eace6003bcff3e73ab1182ce8baecb32c97aee8b88c0001de0b30b11a1dd90c4616bb436aa7a185c07059433c2d0d01c003bead14097c42d562ce8b82d039e171517,
n 37 4 [425,49,51,46,50] 0x2a2ca91c011f2472d5a4703fbc8e219d1ab01a478dd91dd91d596acaa2e011f48e0b,
n 37 4 [49,51,46,126,114] 0x477600ef15cd1600efbb0047ecc91c16df25878047c2d10b882e216885c4171,
n 37 4 [461,49,51,46,50] 0x16edccb45c011fa2e20ef51728590c16885c417111ddb9aac91c023f45c2e2171,
n 37 5 [49,51,46,50,126] 0xb32b82fcb5600ef5591e3eaca0077888f768b3fc7c580088e0b3008faacb32c97aac023e2c5b93f10b80e0b227785c501c447bb21a08fd0c2eec162c6ad1142d562cc023e0b408785c4011f,
n 37 4 [420,49,51,46,50] 0x1516548e008f923a8ba4703fbc8c2c19ca16060ba2ebb732355c5968ba47a2e91d1,
n 37 4 [437,49,51,46,50] 0xab45d583bdda47083bead238590c168858182e22373bb162ead45e21710b,
n 37 5 [49,51,46,50,114] 0x1de002238001de91d921e91e8bd9a8b91e3e8ba4759888ee6008f9fe3c023e91ce6001df16a2e7f9fa2e91d1616e15f0b8c074494ff10b407111dcc867fdf430b3980077c5a265bf885a2e248e1745c1648f1517,
n 37 6 [49,51,46,50] 0x44739803be2c46c94f8b39a2388d11d7766011f11a553c023ebb44711801deabb3a2e2b543e8baac00ef1511c4701d0d76e1cf4311a23aec00ef1603c556e13f88a0077aad6648f01c2d45daa5e1648eb3517]
def nb5 : Array Node := #[n 38 3 [112,110,109,47] 0x12be41ba570306f9034ae03eb36c7f2314f4ae18a78033c0c314feb,
n 38 4 [45,112,48,110,47] 0x306f9034e70d2d3ae1e6a06a8029ea8053d2be41ba5703257eb4ae925e7a57547,
n 38 3 [112,48,107,106] 0x12b80fad2d34afa6481aa3a5794ea81ca71293d209cf,
n 38 4 [45,112,48,47,107] 0xdf4c9034a6d2a81a538ee53a66d276064afd695f251cf2574e9a57547,
n 38 4 [52,112,48,109,47] 0x4af906e95f4f387a64d47c3cd474aea8e00a7aa38053c0c1be40d2b80c019e214f92f3c0d5,
n 38 4 [52,112,48,47,106] 0x32969929b4aa3a574a7004fe53a66d2013f4ae0300678dabe51cf01e9a40d5,
n 38 3 [422,52,45,48] 0x2575474ae06a81a5701d520d9f4b2345f4af9033b033b,
n 38 4 [52,45,48,440,47] 0xcb803f329d39c34a6d2be41ba57009f92baa3a570306f9033b01aa0695c075,
n 38 4 [499,52,45,48,47] 0x367d3794af906e4aea8e95c0c1be406a81a5701d73879c3252bd474af51c0ea075,
n 38 3 [419,52,45,47] 0x12b8027e95c0c760695c07548367f248963d2ba40ea075,
n 38 4 [52,45,48,47,415] 0x186d4ef24029e94da6a392b8027e4ae9d34af5018ec07a69034ae033b,
n 38 4 [418,52,45,48,47] 0x94da52b8027e4ae9d34ae063b01e9a40d2b80ced94cda66d51d2b804fd5033b,
n 38 5 [52,45,112,48,47] 0x961cde536c34b329d96b47b0ca55ecca7618053c964bfa6c885e48053d3695c0dceb3f7781ba57c92bb4ceb448fb4d2b920006781b20033cfdfec8183701920033cb9de481b4c03ac000cf,
n 38 3 [45,110,107,123] 0x12a8053da6994e03aca74aea8e95ea392bd4949e4ae010f,
n 38 4 [45,48,110,47,107] 0xdc0754a71dca7a92014f4e490fe969d47257aa57004fd2b804fc95ced2baa3a57,
n 38 4 [52,45,110,109,47] 0x9c8374e9837ce9a5a7d751f20dea392be9aa3f5d41be6a954019e030c53c979f5]
def nb6 : Array Node := #[n 38 4 [409,52,45,48,47] 0x2738691a2f8027f90963f4d2060df203540c2c075c837c8374e9a74c95ea07503,
n 38 4 [52,45,110,47,123] 0xcb4d294e9b94e95d51c95c013f4ae013f257009fa5500678259e487fa80d2bd474af5,
n 38 3 [590,52,48,47] 0x129b4818ec06a81a571a2fe495c4b1e94af525703,
n 38 4 [52,45,48,47,439] 0x37d3253696b6792bf5a57004fc95d51d2b81aa3baa551dd474af5,
n 38 4 [430,52,45,48,47] 0x253694ae009f92baa3a57a8eea9547751d2bd5969a66d2b804fd2b804fc0753b,
n 38 5 [52,45,48,110,47] 0x129d969cf81b91f7d994e06e9618014f4327b0d2c80019e95c0dc027f9004fc0dd2bb2013f67d7804fd2bf592b910bd2b804fdd60029e9547400fd474ae4d590019e841f66a06e00014f00033ea4ae0033cb9de4af5547,
n 38 4 [52,45,48,107,106] 0x3206fd6969a74c9d325706e009ff5e9a74d391d8033c069d34e98139e51cf3b,
n 38 4 [421,52,45,48,47] 0x129b4d47c837a8e258f5474818ec07a69030b01d47c837c8374e9a74c95d53b03,
n 38 4 [52,45,48,107,123] 0x6f900a793869b00a7a575474af51c95ea3a575474af91d8033c060087921fc7751d2bd47,
n 38 4 [689,52,45,48,47] 0xd3ce1e9a57004fc95d51d2bd4775aeeae9a57a8e95ea06f9c3252bd474af51c06775,
n 38 5 [52,45,48,47,107] 0x67e9b3bff4d2014f248fbe9d30053c4a7ca6cbb5f36966a3b4dfea3a57eb2572957a57a8eeb129f2009fa15bc027e95f24aed3a8e954769a5724025380019e764800cf420f9277a63b2570019e7eff2573b547,
n 38 4 [423,52,45,48,47] 0x9ce1a52be41b92baa3a57007f8ec1babba74c1695ea3837c837ce9a74d351d2bd474ae03,
n 38 3 [52,109,106,123] 0xd354700a793a729c95ea3ca703540ea03a9293c0614af,
n 38 4 [52,48,109,47,106] 0x19257a8e94e009fca7a8ed300a7e9837249fe993501aa3b033b018ed503,
n 38 4 [52,45,109,47,123] 0x19274d29d3729f4d51facce6f249fd472570354063b033b018ec075,
n 38 3 [432,45,48,47] 0xaee9baee16009f82d51c2c0c7603540ea030b]
def nb7 : Array Node := #[n 38 4 [52,45,48,47,724] 0x652d34de9a57547004fea3e9aa3804fdc59e030067818ec06a81d4075,
n 38 4 [433,52,45,48,47] 0x69a6f4ea38027f51f4d51c027e063b01aa07501d40dc9d39b257a8e013f033b033b,
n 38 5 [52,45,48,109,47] 0x25381bb4afd9229781bca7674d860053d0b5ec3d3641d751c0dceb42df81bd476400029e0eb0364ec1b8ed9030373b69b79d818033c06442f033b0033c0053f4d5400fd40da63aea380d123e075547,
n 38 4 [431,52,45,48,47] 0x94da52b8027e4ae9d34ae007fe6b5dd5d305a57a837c837ce9a74d2a8e013f4ae03,
n 38 4 [52,45,48,106,123] 0xc83700a793869b00a7837004ffac95c14af249f804fc0d503a80ea06a81d4075,
n 38 4 [540,52,45,48,47] 0x120df0d351c013fa8e258f5474818ec06a81d4075641be1b4c95c027f51c0ea075,
n 38 5 [52,45,48,47,106] 0x1d69698fa74c029ed32297e9a4014f129c1ba6d0e9f360025383ac027ed33ad0b7ed3009f935699fd40c019e03295781d400cf129c1b8ed0ade76060dc064d74d5240da63ac027e033f7781d4013f,
n 38 4 [520,52,45,48,47] 0x4a6d295c013f2575474ae007fe40d5dd2061603a8e06f87969cda6a3a57a8e95d5,
n 38 4 [519,52,45,48,47] 0x1a69bd30d17c1ba570963f4d2b818ec06a818580eace1837266f4d51ea07503,
n 38 5 [52,45,48,47,123] 0x29e0025380029e95d93fe95ea3f5aa3914bea3a5775894f86009fa1d3c027e95d860029f36a8e85afa8e95d3606d30f03a8033d523efd40c00cf129f0c765daf3b0361800a7cdaa864fa81a6ea4ae0751c064af5547,
n 38 6 [52,45,48,47] 0x4a7618053e6d97097cdb0d29d94a7037eb009fb2c9cf009f81ba53b200a7b4faea392ca0fa8ed30053c94a764019e7606ec9df3b6529c0dc014f24019f569b27bea48029ed37592b8033c0d51dba9e064aeeb547,
n 39 3 [199,171,198,518] 0x87c31c043e0b18e021f18e021f347bcc9af03010f9638c53c075,
n 39 3 [516,199,171,198] 0xb010f98b818087cb1c2c07536e021f607174fea07503,
n 39 4 [199,171,198,272] 0x87c050f6336e630143c043e36e16c89f0b7b36e7b643f974fc2cdb82c31dec043e7b0c70b0087c0c6dea050f546dc0c0a1e0355b58087cd6ab03010faa0b037b0182ea7b,
n 40 3 [183,168,434,186] 0x187025789c5e1604af36730e16642796a3c095e5a8f025780c2b5f067,
n 40 3 [515,183,168,186] 0xb02579b381812bcd28f0b01c4c3812bc4e2f885c42c60ef]
def nb8 : Array Node := #[n 40 4 [183,168,318,186] 0x18725808fc095e011f92cc38095e16d37b02579eda61604af058c3c4047e88c3858047e0614ed604af3585381812bc0695af036b30e6b647f983bc0c61dac160710182dad1,
n 41 3 [170,781,173,192] 0xb579867a8231f10670147b14bc531fa8867ca30ee3,
n 41 3 [514,170,173,192] 0x16af3e3a8853e20ef719433d4118f88338867c531f,
n 41 4 [274,170,173,192] 0x292d8ea6325955e30a700f50070a7e35403aaf8cae3558071433b4c051f500a3da619d501478a19eac19c50147aac33803b1f3dc6c34f0070cee3,
n 42 5 [12,159,32,31,25,152] 0x2365936694da4a5317235c54bcd5cbf8f93b005bd33691dc594ef2e4c19e4f25dd2691a72a4e2d1,
n 42 5 [13,159,32,31,25,156] 0x6532669c92ee1cf262f595162a5e68c9d9977430067d336921c5950e4f2c19c1cbf2ef96965cda99451d5,
n 42 5 [13,12,511,32,31,25] 0x25cc75ca8b152f3cacccedf4f5903de58b98067d148d3f27462c87671ab9802df5dd59b5328a38efe3ab1067,
n 42 5 [510,13,12,32,31,25] 0x25cc75ca8b152f39321a4d234e549a1e58ef2d2cb1d9451e4f2c19d94cda66cb1658b464d0d5cb3b,
n 42 5 [508,13,12,32,31,25] 0x1390e72e46b8a979c725dd148d3f27462c00ffcd6bbab36a651479388339ce6d33698b2c594863b,
n 42 6 [13,12,159,32,31,25] 0x25873794db0d2c94e7179459ccb91496c693192ca495a7d961bf9cc133ecb0dbce62cd376649663ad17d629d726233acc73e2393645993665b1d62c9c5a4c5eb4582cf2d92ccc81ec8b3272e6d964d9a6f2ca659f594f2c500f8e0b3,
n 42 5 [12,32,138,31,25,152] 0x2335936694da556b16afe4ed05d33693b6b5314753c8d729a5e62c5268e4bba2934e4344ed4d143,
n 42 5 [13,12,138,31,25,169] 0x652a7e648d71d7154ecc6bc58045e99b4c5a9a3d7121a2934e43450d4dac51c2bbf1aed6935cdab271067,
n 42 5 [13,12,32,507,31,25] 0x248c39f2b32abfd252301178a979a2eccb121a2934e8f5b303e3c9d143a91a0bd77566c762d5f54a28f271067,
n 42 5 [523,13,12,32,31,25] 0x248c39d4d16534bce24345234ea68a1b58edad26b1db58a3c9c419d94cda66c5538b8a1c50d56b3b,
n 42 5 [693,13,12,32,31,25] 0x1391d72e46b8a979c725dd148d3f27450c00ffcd6bbab36a6514793883388e6d336945a1c50e23b,
n 42 6 [13,12,32,138,31,25] 0x25873794db0d2c906fd9618788c133ecb0e3c462cd37664966a6733acc91e7353645993664b00b3888d0f24311c72896ded27b2dc5243eb438fc747ae23aca6eb44a6eb436b64b344ffb22cc96b9b3593669b0016af82cdad2659f5a4dad1]
def nb9 : Array Node := #[n 42 5 [784,13,12,32,31,25] 0x2721ce5c8d7152f38e48d14adc793a317963bcb4b2c765147028fb2e3923c91a56d2b71658b2a4d53bcb,
n 42 5 [478,13,12,32,31,25] 0x4e475cb97315208f1c97745234fc9d1436b1db5a4d63b35964e20ce23cb9a52d29653438a1c553b6b,
n 42 5 [506,13,12,32,25] 0x28f3c5e5163ce566202e8792180bc59431631688a868bab2760d9f1db3506cfaa536b29aca752aa93cb8b2d275452ccd8367d36ca41b3e494d2ca4b29a4a4a4d6e25b49a629b1da6a48ee6d5,
n 42 6 [13,12,32,31,25,152] 0x1660099f6f3facc9b349669b34cde5376736964ac3af280099feb1479e2f28b1e72e4525b1a4c64b2931549fc4004cff5a202e8792180bc72896ded27b2dc52431631688a868b04cfd9d40000267d376649dcd8eca659a27fca67651da4cb33207a4ced1,
n 42 4 [504,13,12,31,25] 0xf31ae1cf121a3e60187801fe35eb5dd59b938833946b918be6b654316251ca65,
n 42 5 [13,12,561,32,31,25] 0x1390e72e46b8a97991e48f2b695b49587be5eb2321e56d2b692c5950d1003ff35aeeacda994a3aacb55975,
n 42 4 [459,13,32,31,25] 0xd39770e7e4e8b72734e0187801fe5deb5dd59b3103c51e24344d3a590d1e4e19d271,
n 42 5 [13,12,32,503,31,25] 0x1391d711b9e52d29697345e52d296916392ee8a469dc4be8f5a1a286007fe6b5dd59ba9ad535ab1067,
n 42 6 [502,13,12,32,31,25] 0x4d9a66f29bb39b4b251e78bca2c79cb91496c693192ca4c405d0f2430178e512dbda4f65b8a4862c62d1150d165980099f26b36a93669ba94daca6b29d4aaa4f2e2cb498005993669b2cfad1641bf15841e8b16af95d6432b4fa2e2ef21fc7440099f,
n 42 5 [13,32,31,137,25,156] 0x328bdd991a18bbbdad8d3ad9187392f62f5951658b150cab608f565aa3ba9daa3b54765147,
n 42 5 [13,12,32,137,25,195] 0x19256fac73cd8eb956c238a8b2c58b16b6f634e175f8e77b44a7b8b5b56cea3ba9daa3b294755975,
n 42 5 [13,12,32,31,699,25] 0x11a723ae9beb497235c5eb55cf8a979c722ee43b345234fc9d18ba8ed5b3f8f5aeea8eca28f271067,
n 42 5 [410,13,12,32,31,25] 0x16d36b65c8d7156c11dec86f6b6f634e53da1d47755b5476528eab2ea23256e6cb1658b45ed0ea7753b,
n 42 5 [749,13,12,32,31,25] 0x49187395162a5e6022791a291a7e4e8c5d4775aeea8eca28f27106765371658b290ceea775,
n 42 6 [13,12,32,31,137,25] 0x44bf11b4e3d9f2e236347b2b6c32cccd5ec35b641d6539c5e516732b317d716eb17aca758b35b31f5847296dec4675960fc46f6c805981d62bdc59ec5eb45d593b231db35119dd99dacd5b3a8b32dacd52dacc76536b29aca752ab675cb7b65d980a3ea7b,
n 42 5 [512,13,12,32,31,25] 0x1390e72e46b8a979c9e4bba4d234e549a1801ff9ad77566d4caa650147e4ea47923ccda66d25532a9a28726cb]
def nb10 : Array Node := #[n 42 5 [687,13,12,31,25] 0xf32179b234d90bf988e223430c0790c4710c07a25b7bf33d96e2f3a80b9d918ec05ea233b79d66d5799da6ea93cb8b2d27544a238b0c07a2c4650c078a5b63f33196cbe68b21962290e2d12b2d4ea5365955,
n 42 5 [551,13,12,32,31,25] 0x491e1a4a8b152f37b21bd8343cf6929ed0ea3bad775476528eab2eac91e196cac6563450deceea775,
n 42 6 [13,12,32,31,25,156] 0x3ad2c24f4add996de5d366490bcd91a6c85d2230467d919eeb17aca7597acb16468beb8b2918a4b63498c960233fd71000119f432d9d6583f2da1a4862f5a2fac54345d5865f5cbb3658133f5b35405cec8c7602f5119d9359b5493b4dd4a6d653594c0eb436598e7f2ea43,
n 42 4 [550,13,12,32,25] 0x1721af1c8bbf27462ea3b54aa65938c9c5239f24954cb2719389d935,
n 42 5 [13,760,12,32,31,25] 0x4e439cb91ae2a5e71c97745234fc9d18bc91e48d2c21f4d9a9954cb271938e4764699b48ecaa65938c9c55,
n 42 4 [782,12,32,31,25] 0xaee00ff1d728e00ff1ae28f5dde619c01fe5dc19ebb8d3f270678ba8eea76ad77a9ad565867,
n 42 5 [13,12,32,31,548,25] 0x19c323c3231d724a8b14c6298ca022791a27b44f71e4e8c5d4775715fab6676a8eca28f271067,
n 42 6 [726,13,12,32,31,25] 0x1242f36469b217488cbd658b2345f5c5948c525b1a4c64b07580467d12dbda4f65b0ebe4f18b445eb45d405cec8c7602f5119d9359b5493b4dd4a6d653594ea5552797165a4c075acd3644bf2584fe9bb324758bd68b3ac0233eb31d95a7d5550f8eecd5,
n 42 5 [13,12,31,121,25,169] 0x64563b3738b0d7634b79a5b98eb92c68f5c4871434486967cf535aa3ba9daa3b54771067,
n 42 5 [13,12,32,121,25,195] 0x6494beb3af361ce96c6f30553cebb18b14b7ce890e286890d1434b56cea3ba9daa3b35ab1067,
n 42 5 [13,12,32,31,545,25] 0xe69c873a6fad25c86ba2ecc54bce392ee8f5aaf3d148d3f27450ea3b56cc5abf5aeea8eca28f271067,
n 42 5 [406,13,12,32,31,25] 0x25a6d2d8d16c696c6f38e4bba2967cec68a1d47754b54766b5620ce73252e6c5638b8a1c50ea7753b,
n 42 5 [228,13,12,32,31,25] 0x4b98eb8301ee62a5e7121a291a7e4e8a1d4775aeea8eca28f27106765368b438a1c4eea775,
n 42 6 [13,12,32,31,121,25] 0x9e9e736177b3e5ce694ef652d86599963d8696c83ad8ce675995fce6c6c805983ae22343c90c471650fad0dd68f5c4eb166967beb7cf14b2198dd6898dd687564ec8c76cd446776676b356cea2cc96b35496b31dd9d5ad8cd76789eac6aa4f2e2cb49d51,
n 42 5 [426,13,12,32,31,25] 0x2723aea791ae534bce392ee8a469d4d143003ff35aeeacd811bea6ac64e22373ccda66d22c5a9c64e3266b,
n 42 5 [424,13,32,31,25] 0x34e42f36044f4d90b9a70113f939ce2c089e8b39f270227b9392d8cd398c97c9c69ea02e76044f1d80bd4044f3b1a7acdaa34e769ba94daf939aca7572789cd0c089e4339c4089e892decd39ec97134e4345c793a28b4372789ae4ea9335c55]
def nb11 : Array Node := #[n 42 5 [544,13,12,32,31,25] 0x25cf0d2c68b63082798d3121a291a763450ea3bad7754766b5620cecb9e192c58b638bdc5eceea775,
n 42 6 [13,12,32,31,25,169] 0x3ad2c61f4a5d992de5d36649cbcdb9a6ce5d273006ff594000037e2c9675995fc97164801bec39f75a3d713ae3d71437321f5a1c5cd12dbda4f65b0eb438a2dd714345d585ff56bb3358133f5b35479cedcc763cf5399d9359b5493b4d8eb8b359923daeb16aa4f2e2cb49d51,
n 42 4 [542,13,12,32,25] 0x1721af1c8bbf27450ea3b54aa65938c9c439f24954cb2719389d935,
n 42 5 [13,714,12,32,31,25] 0x4e475cb91ae2a5e71c97745234fc9d14311e5cd2dc5f4accaa65938c9c727682e99b48ecaa65938c9c55,
n 42 4 [790,12,32,31,25] 0xaee00ff0e728e00ff1ae28f5dde619c01fe5dc19ebb8d3f2706743a8eea76ad77a9ad565867,
n 42 5 [13,12,32,31,541,25] 0x19c373c3730e724180f7314c6298cb121a27b44f71e4e8a1d47756ee7ab6676a8eca28f271067,
n 42 6 [738,13,12,32,31,25] 0x49cbcdb9a6ce5d2733ac001be292d8d263259498f5c50dcc87d68717344b6f693d96e29218aeb44575a1d479cedcc763cf5399d9359b5493b4dd4a6d653594ea5552797165a4c075acd364f4f258c1e9bb324006f81d68f590cebb31d906fd5719f8eecd5,
n 42 5 [526,12,32,31,25] 0xaeec39b007fa6d875dc00ff28e3cf1600ff458f3947007f8a392d8ebb98c9651d5dc3380ba1803fc8602e19c01fe0ce5b7baee7b2d867aee431470cf160ce28e868bab0cec01fe3b61d400ff3b4dd6bbaa9b3b577a98daca39acc7528ea9ef2c33b2cf75067,
n 42 5 [721,13,12,32,31,25] 0x5b230e72a2c55b0470113c8e20687adc793a31751dd56d51d9451e4e20cece1919336b71658b29eeb975cb,
n 42 5 [731,13,12,32,31,25] 0x4b730e70603dcca0827a596243452cf9f93a28751dd52d51d9451e4e20cece1b993369663438a1c6ad756b,
n 42 6 [13,12,32,31,25,195] 0xb31e5ecd2001e5d945e503cbf58a72f17868b3972b0c59cd98ccb1ec654dc51fff103cbf5a242e8786432178b0c59cd9eccd5ef719b218b18b4454345bcbb17fd66ad9d4b3ad9d4ef0c7766761667754dacea769ba94daca6b29d4aaa4f2e2cb49d51,
n 42 4 [539,13,12,31,25] 0x7991873c4868f98061f51dd6bbaa3b883386b918be6b654316251ca65,
n 42 5 [13,12,613,32,31,25] 0x49187395162a5e6c91e1ada56d254e2f97ac8d0c5dd6d2b692c5950d1a8eeb5dd51d94a3aacb55975,
n 42 4 [758,13,32,31,25] 0xd38113c39f938113c6bb939a700c3ea3bad775477c9c51e24344d3a590d1e4e19d271,
n 42 5 [13,12,32,538,31,25] 0x25cc75d973c34b4a5a5ce2c35d2d29691624345234ec5ef47ad0d143a8eeb5dd53ba9ad535ab1067,
n 42 6 [417,13,12,32,31,25] 0x5983cb94e5e2f0d1672e5c31496c693192ca4c485d0f0c8642f1c344b6f693d96e29218b18b4454345d6cea77863bb33bab0cec959aa4acc76536b29aca752aa93cb8b2d2754400f2eeb4593d3c562dfa2facaeb21912fd1687f90fad1166ad98ecb3]
def nb12 : Array Node := #[n 42 7 [13,12,32,31,25] 0x629fa5876736cb157e6d87669658d5e539f5c5b2962f8b39f59595992fad8c96b3fb192d664b163e223eb43658b3e8623eb8b2b32df5bd92c5af7b2dacc9eb4317ae28beb88bd6868b63afd59b33b11b8abced9b3a88eccec9b3aa6ecea4d99da6dd653b36b15ac3ed653b3a8aeb49d9e5a2a94fcb49d9d51,
n 43 3 [379,61,155,26] 0x3c3cec01cf083c3c9b83c616f10787fb74526884035f,
n 43 4 [65,379,61,66,26] 0x1b3e00e7846b93704c1c311aef6e4b7ce884035f0697c108f3b9b301f8ec216f271067,
n 43 3 [56,378,155,26] 0x3c3cecc8af083c3c9b83c616f10787fb74526884035f,
n 43 4 [65,56,378,66,26] 0xd9f0073c235c4dc960287c46bfb744f6884035f0697c108f3b9b2e3f8ec216f271067,
n 43 3 [56,61,155,245] 0x7af0073c2d64dc1e30b78b5fb74526884035f,
n 43 4 [65,56,61,66,245] 0x4b0073c235c9b8260e188d7f6e89ed10806be6b0423c287f30c78ec216f271067,
n 43 4 [704,65,56,61,66] 0x2960287c52df3a2100d7c0f5e6b1d842de4e20ce35d2c039e1ae126e1af17b73b6b3b6b,
n 43 4 [365,56,61,155,26] 0xf0f3b0073c20f0f26e0f185bc41e1fedd149a2100d7dac1e1e618f6b03d79ac25c7f35c4c07f1,
n 43 5 [365,65,56,61,66,26] 0xd9f0073c235c9b8260e188d7f6e89ed10806be0d2f8211e773665efe3085bc9c419d88fe35d88be35d2c00df0b113c00df8b0d7e26b,
n 43 5 [65,56,61,66,155,26] 0x1af55c6bd574b1ae022f4b4d846b93705c6098386235fdba29344f6884035f6baae35dac7696d665efe30f1864e3271,
n 43 5 [606,65,56,61,66,26] 0xd9f0073c235c9b8260e188d7f6e89ed10806bed755c6bb581ebdae6f8c3c61938c9c46bd571af55c97c61e30c9c64e23b,
n 43 5 [535,65,56,61,66,26] 0x9635c045e9611ae4dc13070c46bfb744f6884035f0697c108f03d7a58ec216f27106701178d701178d74db070b070bdc5ee26b,
n 43 4 [65,522,61,66,26] 0x4baae00e784045e4dc14b0143c35fdba296f9d10806bed755c108f03d79ae6f8c216f271067,
n 43 4 [65,56,61,560,26] 0x6b8039e10117937052c050f890d14b7ce884035f03c3c108f03d79ae6f8c216f271067,
n 43 4 [532,65,56,61,26] 0x46b89bc46bfb744201afb58ecd610b7938833a58d700e792c2050f25c4f9c07af6b3b]
def nb13 : Array Node := #[n 43 5 [531,65,56,61,66,26] 0x9755c01cf0808bc9b82960287c4868a5be744201afb5d57084781ebcd737c610b793883386bb12fd2d893e9600df0f57c00df8b123e23b,
n 43 3 [407,65,56,113] 0x1121b8c3c61938c9c78c3c61938c980abe4b6b,
n 43 4 [65,56,66,397,113] 0xe30f1852c20287981bd2c055f890d149a2967cfc61e309ac5cff4b05b7e3271,
n 43 3 [65,61,527,26] 0x111ae0eef846b8157c18806be0f0f1d8073e4e20cfc610b7,
n 43 4 [65,56,61,468,26] 0x4b4da5846b8157c14b7f788d70eefa2969bff44201af83c3c7601cf35a58ec216f271067,
n 43 4 [407,65,56,61,26] 0x235cc0de1890d10806bed63b35878c32719388039e35c961e30c9c64e2764b6b,
n 43 5 [65,56,61,66,26,397] 0xaaec95f25b147d2d36961718235cc23e0a580a1f149a243452df3a2100d7cd635cec211e9736963b0f1864e3271,
n 43 5 [467,65,56,61,66,26] 0x4baae00e784045e4dc14b0143e243452df3a2100d7c34be7755d2e6d2c761e30c9c64e21ae97369737c61e30c9c64e26b,
n 43 4 [296,65,56,66,113] 0x9610143e243452cf9f8c216e07af35ff7938833808bc4dd2c0abe26f104e3c16df,
n 43 5 [296,65,56,61,66,26] 0x969b4b08d7306782960287c4868a5be744201af8697c6bb581ebcd737c610b7938833aabcda5cda58037c3d5f0a1c50e23b,
n 43 3 [350,56,66,113] 0x3d78b760e2dc3390c19cf619dac5bb0716e055f3581ebdac33bd867,
n 43 4 [65,56,66,113,303] 0x9838496c1c2c1c313da24344f713007b582dbfc610b72e7f9ac0abf271067,
n 43 4 [188,65,56,66,113] 0x9610143e243452cf9f8c216e07af358ee20ce1ae055f137884e3c4ddac16df,
n 43 5 [65,56,66,26,113] 0x1be9660ffdc2fee60e96125a117d2ffb9377f7304f8157d2c4de200df8a1848600df438851006fc50c9b90c01be138f89374401bf17b4b3d8037df3c496d6e33b08edc6d61359833dacec9b8ecc23e16df6b1373b25b5ff73592cedfdc0037d1006fa4dad1,
n 43 4 [56,61,66,529,26] 0x1ac76d69635c01cf01ebdacec235c9b82e3052c050f88d7f6e8a4d14b7ce884035f,
n 43 4 [500,56,61,66,26] 0x258d70073c235c9b82960287c46bfb7452df3a2100d7dac76d607af358ec216f271067]
def nb14 : Array Node := #[n 43 4 [65,61,66,528,26] 0x88d77b74b1ae01cf25c4f9c235c9b83101af82960287b58ecd7106703d79ac7610b7,
n 43 5 [65,56,61,465,66,26] 0x4b1ae01cf008bd3611ae4dc14b02878200df1eaf86235fdba296f9d1006fb3ffd10806bed63b6b03d79ac76cfef67ef9ac216f271067,
n 43 3 [464,61,66,26] 0xd9f0073c5b808bc2dbe16e60e2dc338ec19cd60ce2dc751f,
n 43 4 [463,56,61,66,26] 0xd9f0073c5b808bc2dbe16e60e2dc3390c19cf60ce2dc035f6b1db581ebcd63b16e038f35867681f867,
n 43 4 [350,56,61,66,26] 0xf5e1a5f0073c5b8697cc01e16e60e2dc3390c19cf60ce2dc035f6b1db59d9ac0f5ed62dd839ac33bd867,
n 43 5 [65,56,61,66,26,303] 0xd725808be6c039e130704045e609f04c1c313da24344f6884035f682f9ad3bded63b6b3b358ec216f271067,
n 43 5 [304,65,56,61,66,26] 0x367e6c6b846b93704c1c311afedd13da2100d7dac76d6766b1d842de4e20ce011792d83858385ee2f716b3b6b3b,
n 43 5 [188,65,56,61,66,26] 0x1b3e022f4b0808bd08be0a580a1f121a296f9d10806bed63b6b03d79ac7610b793883386bcd801be1eaf850e28713b6b3b6b,
n 43 6 [65,56,61,66,26] 0x19e5e960117a627e6c35d9ddf360117b3b3d2c35c01be15570006fb3afd55c001be14c70006fb074c70006fc401bf10006fa18037fdb80037e200df880037dec01bef9c0006fc400df04006f80d7c006fc59d3ed61aecf1f3b55770179d86bb13fdad55d25de764b684fb5a6da11ed64b68379da6c000df0400df7180001be8801be93000df,
n 44 3 [288,62,162,27] 0xa97a18039e66152f24e3300e44f51daacb54cc038f,
n 44 4 [63,288,62,64,27] 0xeb8e70073ccc739271998399d476a9ad53300e3c73a18191e871661af2199913e5d4028f,
n 44 3 [55,321,162,27] 0xa97a1930de66152f24e3300e44f51daacb54cc038f,
n 44 4 [55,63,321,64,27] 0x75c738039e6639c49cc6011f8e7430323d0e2cc2be4333227a8ed535aa66038f55975,
n 44 3 [55,62,162,390] 0xd73c01cf337b24e3300e44f57b0087aacb54cc038f,
n 44 4 [55,63,62,64,390] 0x630073ccc7392719983999ec0c8f0777ccbfe4333227a8ed535aa66038f55975,
n 44 4 [596,55,63,62,64] 0x3363011f98cf64333227a9ad53301c7aacba8e76300e787399893a1bda1bd9dd4010f]
def nb15 : Array Node := #[n 44 4 [55,347,62,162,27] 0xa97a18039e66152f24e3300e44ef6152f32ffbd8d73cf666615f33a8ed565aa66038f55ecc35f5,
n 44 5 [55,347,63,62,64,27] 0x3ae39c01cf331ce49c6660e6639d0c0c8f438b337f8073322765278e764378e76379733493f999eea3b54d6a9980e3d565abe5d9f1f5,
n 44 5 [55,63,62,64,162,27] 0x1cf41c73d07631ce75d8d166639c938cc01c6660e66f741c73bd90d8deccdfe01ccc0399d476ab2d535aa66038f55975,
n 44 5 [707,55,63,62,64,27] 0xeb8e70073ccc739271998399bdd071cef635cf7b8b00e6601ccea3b54d6a9980e3d565d473d071cf41cc601ccc039990f2eb975,
n 44 5 [462,55,63,62,64,27] 0x18c739d763331ce49c6660e6639d0c0c8f1ae7b190ccc89ea3b54d6a9980e3d565d4eb8e73ae39d16c1ccd83999edaead75,
n 44 4 [63,595,62,64,27] 0x31d070073ccceb92719b18047f51daa6b54cc038f7ba0e0647b19ee2c0399913e5d4028f,
n 44 4 [55,63,62,533,27] 0x738039e6675c938cd8c023f054bc0c8f633dc580733227a8ed535aa66038f55975,
n 44 4 [460,55,63,62,27] 0x198e71277b219eccc89ea3b54cc071eab2eac639c039e6333008fdecc686d75627,
n 44 5 [55,483,63,62,64,27] 0x63a0e00e7999d724e3363008fdee838323d8cf71601ccc89c39da03ec6b04f63f2e1a4f9990ea3b54d6a9980e3d565abe5da55f5,
n 44 3 [329,55,63,117] 0x39980733a8ed565d403998073302af98def2eb975,
n 44 4 [55,63,64,358,117] 0x1ccc0399b1998047e5e0f630157c0399807333d8c3bec614afa8ed565aa6b55975,
n 44 3 [63,62,457,27] 0xa8eea6639c0abe33a8071e152f218073f2ea014780733227,
n 44 4 [55,63,62,416,27] 0xc68b63331ce055f19b18007e152f218073cf6c64333227a8ed5636927aa66038f55975,
n 44 4 [329,55,63,62,27] 0xcc739783ccdec867b3300e6751daa66038f559750073c7398ccc0399a198def2eb975,
n 44 5 [55,63,62,64,27,358] 0x5074ecf98d8cfec68b6333007198e7314f8cd8c023f3d8e7430647b1c5b190ccc0399d596a8ed535aa66038f55975,
n 44 5 [414,55,63,62,64,27] 0x31d070073ccceb92719b18047e2ebf43a0ec716c6433300e6751daa6b54cc071eab2ea1cec716c71601ccc03999ef2eb975]
def nb16 : Array Node := #[n 44 4 [298,55,63,64,117] 0xc666023f00733227633d800fea3b54d6ab2ea75c49d8c055f0a57893d413bf,
n 44 5 [298,55,63,62,64,27] 0x6345b1998e73fdf8cd8c023f175f8e77b633dc580733227a8ed535aa66038f559755078b638b63f2e1a4f9990ceea775,
n 44 3 [254,55,64,117] 0x6344ec1d13d476a9aeaf689d83a2702af9ed8daead75,
n 44 4 [55,63,64,117,364] 0x333073331b073360e66888f7b052bc03999139877cf6055fa9ad51daa6b55975,
n 44 4 [188,55,63,64,117] 0x6333011f80399913b19ed0ea3b54d6ab2ea1ce055f1277b0a57893d413bf,
n 44 5 [55,63,64,27,117] 0x3cbb1983800fccc003f3076333319987d8c007e49c003f2ff78157d8c49dec01d0ccc8600ef6667b3fdfbda19272198a7c295ef624e86637b001f9ecc686001fd7cbd4eccc77e5ceea66af97a9d9271df9709dfd493abe5ead6c66bf2f89eac6af97ae5bdb2fcb80a3ea7b,
n 44 4 [63,62,64,442,27] 0xa8eeac639c01cf6bab13998e724e33a80e3c66c6011fbd90cf7500a3d8cf64333227,
n 44 4 [55,62,64,586,27] 0xf6437b631ce00e7bd98d0ccc73927198038cd8c023fa8ed565aa6b54cc038f,
n 44 4 [454,55,62,64,27] 0xc639c01cf331ce49c66c6011fd476a9ad53300e3dec86f6c67b2199913e5d4028f,
n 44 5 [55,63,62,413,64,27] 0x18c738073c75d166639c938cd8c047e33f2e349f337b21bdb19ec86d1ff69079eccc89ea3b54d6af974807aa66038f55975,
n 44 3 [771,62,64,27] 0x3ae0c8f0073d139d70a57913983a27a8ed535aa89c751f,
n 44 4 [55,729,62,64,27] 0x1d706478039e89ceb852bc89cc1d13bd90ded8cf64344e01afd476a9ad544e038f55edb89f5,
n 44 4 [254,55,62,64,27] 0x631ce00e7a271ce888f22730744f51daa6b55138071ef6437b433db1bda2760e89daead75,
n 44 5 [55,63,62,64,27,364] 0xe7319d78b00e7999838cceb97fbc6660e66d13f3db473dec86f6867b2199913d4d6a8ed535aa66038f55975,
n 44 5 [304,55,63,62,64,27] 0x553e2c73998e724e33307337b21bda19ec866644f51daa6b54cc071eab2ea3ae6360e66c1ccded0ded0daead75,
n 44 5 [188,55,63,62,64,27] 0x2a9e75d8ccceb9987c66c6011fbd90ded8cf64333227a8ed535aa66038f559750e78b7970d27ccd0ded0deceea775]
def nb17 : Array Node := #[n 44 6 [55,63,62,64,27] 0x3457d8c75dbf9f161ced14f8b1d76897b1873f97335070f2ed10f5070f2e6690e1e5d83a438f2ed0ef7b0e756cfa1a83a69fd0c39da17ef6a0e95df4331a3bfded16dc8f7b31b287d0d160f2e337970070f2f5f2f50f2e77e5c021e1e5ebe5ea1e5dafcbe2703cbd5e5c6679701c79e5ebe5ebe5ea1e5f2fcb80a3c797,
n 45 5 [24,23,33,525,57,58] 0xa9f32da56d2a65532b5236697ad042d2b60b442e20b441710354065535406a80d503067,
n 45 5 [360,24,23,33,57,58] 0x54bcda91b34bd6c5234e5898b92bb629a99ba99451c91daac419c6d2369e97a50813c42c09ea03,
n 45 6 [232,24,23,33,57,58] 0x1496c693192ca4b4366691986da935d094175a2c4b6f693d96e24a37163d44546eec4d02b857104139351b54904e1ba94daca6b29d4aa9a11704ea08013802648996cab920ac52b2995715a31e6c4705a2de6815c00027,
n 45 5 [24,23,33,57,737,58] 0x29d229d35694bab142330b411982661691a746e0b0ae16885c41714aa36066b55acb1f8c216e171067,
n 45 6 [453,24,23,33,57,58] 0xa4b63498c9652421b3348cc36124cdd094174cc50b2dbda4f65b0b482c58f51142dd880385841600f106239351b54988e1ba94daca6b29d450447009e5c5960baa204c9130a72ae49f75585715a35eab2ae284470570582788ac1615d10447,
n 45 5 [24,23,33,57,452,58] 0x91b48da9a5e62846613309a215f054c2d269c16882d10b882e206369019ac066b032470b70b03067,
n 45 6 [337,24,23,33,57,58] 0x525b1a4c64b29210d99a4661b09266e84a0ba6628596ded27b2d85a4162c7a88a16ec401c2c20b00788222386e239206360329845c13031402238260710182c22e55c988e1b88e49570d9f729911d9b1e532ae280982ba4c13858ad264471388f52ae03,
n 45 5 [24,23,33,718,57,58] 0x2a423929694be94a6d49b734bd68216934e0b442e20b44171031b480ca58f5019ac066b03067,
n 45 5 [24,23,450,33,57,58] 0xa979b526dcd2f5a3691b4f4bd28216934e0b442da0b451bca70b4aa36a651472476aa55c06171067,
n 45 6 [165,24,23,33,57,58] 0x1496c693192ca4b4366691986da935d094175a28596ded27b2d85a4162c7a88a16ec4d0b082cd88255c96b1b359255c360980abb59a11704dac1023704dad10261b1324ab86c055d971e6c470596fe680ae0b00ad10157,
n 45 5 [24,23,33,57,58,455] 0x1250c714c6568cc11987a0942cf689ee2547b10913827019170354065147e3030b79303067,
n 45 6 [24,449,23,33,57,58] 0x525b1a4c64b29210d99a4661b09266e84a0ba662c4b6f693d96e24ca7163d44594ee825385655da605765cfb4cab920ac52b0c73ee280094e064d46d5240c6c06536b29aca606555c606101b8ea1552607101a4eb15409c0c8b80c26057,
n 45 5 [24,23,33,57,58,447] 0x4f45756c11c23304661e8250b3d82cf60be942d2b82c206a80d5019451f8c0c2dc2c075,
n 45 6 [342,24,23,33,57,58] 0xa4b63498c9652421b3348cc36124cdd094174cc50b2d815c2b0b244a776538a00253819351b549031b0194daca6b298195571818406e3a8550580ac0ae55cb64a76eaf96caba47dc594eeca714005729e255c2c45d9609c0c26cb88e03,
n 45 5 [24,23,33,445,57,58] 0xa9f30da4b65632b1b523669461c10b4b6705f4a171059ec16f606a80ca51d501aa0354075]
def nb18 : Array Node := #[n 45 5 [24,23,547,33,57,58] 0x152f36a46cd28c38da46d3d2f4a0c5234e547a4aed44ab82c0d5019451da035413c47039303067,
n 45 6 [163,24,23,33,57,58] 0xa4b63498c96525a1b3348cc36d49ae84a0bad141300fb8af7d3d8a7ddd7b340ae15bd82064d46d5240c6c06536b29aca606554d03080cda82004e09d4f6002b74ac53eeeb2f3cd94e0b7bfcd02b80027004d5,
n 45 4 [24,339,33,58,146] 0xd3ba11870f9b0385a20bf300c3da0b881f56380d503e3030b70b03067,
n 45 5 [24,339,33,57,58] 0x1d25929d055e4be8d3843689cd391386c234e00000de16d37b34e7b69859a705863c7a8863800129c0c69ea36a8d3818d80d56d7d35aac0faab8c0c20371d42a82c0e20305d51,
n 45 5 [24,23,33,99,58,146] 0x48bd1576379f4230e1008fc2685a20b4b3e76305a0abe20b881f56380d503a80d5030b70b03067,
n 45 5 [496,24,23,33,57,58] 0x74c7d08cc3d08c385a4d382d10b882e206a80fa58fc60616e16060ce1b17ac6684cc2dec2dec0ea075,
n 45 6 [24,23,33,57,99,58] 0x6f65ef92001bcab93d25856630f25f490037959400378436c1d260e1b0921f7000006f0b2dbda4f65b0b2494e0001bcad911e1618f1ea218e16e82538571040c9a8daa48186ea130388e03157a9175556d7d35aac0faab8c0c20371d42a82c0e20305d51,
n 45 5 [24,23,33,57,58,796] 0x9298c53195a33046610b37825882d11b6ce0b442e20b8957019170354065147e3030b70b03067,
n 45 5 [592,24,23,33,57,58] 0x54bcc2330859bc1285a4d382d10b882e206a80ca28fc60616e16060ce1b74d0b885c40ea075,
n 45 6 [177,24,23,33,57,58] 0x525b1a4c64b29210db07498386c24856000378596ded27b2d85a41628ad1145616094e15c410326a36a9206360329b594d653032aae303080dc750aa0b03880c17544ab86c971e4b2dbc3655c90001bc02538056891701957a84c0615d5,
n 45 4 [348,23,33,57,146] 0x51c362dc6df0385b8057c2c19c160ce1619c1619c0d5018057de6d018b70b01867,
n 45 5 [348,23,33,57,58] 0x2238d98cc8be015f28e1b00175ccdd16e51c2ddd331470b69bd8d9eda616360b1470cfd0671470b7433803858b7058038670b7030a7a8daa14e06360355b594735aac0c51c0088ea82c0c3380c175067,
n 45 5 [24,23,33,57,101,146] 0x1200378a96c6f31b331b73581c023f0b442e20b885a217105c40d5034b019917c0cd6a80d503067,
n 45 5 [740,24,23,33,57,58] 0x146d2ca119842cde0942c6db382d10b882e206a80ca28fc60616e16060ce48da5ba699842e2171036b036b,
n 45 6 [24,23,33,57,58,101] 0xbae269175db7de502eb9f728131b3197e7d8ca1b0ab800bae66eb072983ba662c45605d70ae8b4dec6cf6d30b1b058b1ea2285bb10070b3305803c46644702eb89b307c0c29ea36a853818d80ca6d653594c0c5044704ea66a82c0e20305d51,
n 45 5 [24,23,33,57,692,58] 0x25a437d4a5f4508cc2d046611870b48d39f7058570b442e20b881aa07501abd2c7e3030b70b03067]
def nb19 : Array Node := #[n 45 6 [179,24,23,33,57,58] 0x525b1a4c64b00982eb99bac1ca60ee998a165b7b49ecb6169058b1ea2285bb10070b3305803c46606484d524260329b594d6530314111c13a99aa0b03880c175442eb8fbba4b8f15985ee801bc50bae0ae0b3ef11582c2ba2447004d5,
n 45 5 [24,23,750,33,57,58] 0x54bcda936e69461c6c006f4f575ca085a4d382d10b682d13ef29c2c0d5019451da0354abc47030b03067,
n 45 5 [406,24,23,33,57,58] 0x1d1b7986ebe36d059bfad0b1b6ce0b442da0b881aa03e963b406a818339296362b1f41885c42ea07503,
n 45 6 [24,23,33,57,58,146] 0xfb8055c96c67dd8c136b6cfda125c782baed6147b409a58ccbf3e66d2582b6304c61e1015c4ae203ee04c9601f7318ad1318ac2e268584166c4104ea27500ab92c26a92c260609b598c0abaa68184066d42a82c0e20305d51,
n 45 7 [24,23,33,57,58] 0x264b2b632529fec64b0992130db2bfccc9652f9986c2648add6567845655f85d158a132db2a7dec92b7b2d84c92b0b14ae2e95c452b0b74ae26b2a3c2c12b0b3594df1044c0c913a86c4ea4898186c4c0ca6dfef6b144daca62b144ea6b2bbc0c113033598df5044ea0b15a226060b662fd51,
n 46 4 [9,72,90,91,144] 0x4d4cdc3682e030e76a46dcccda84efcd008785a469f2c175645f82c021ed0b227,
n 46 5 [9,72,67,90,26,91] 0x2301d47dced05ea93374e48a7e90d999b56e5061dcd3b6a46df2c1750bc8bba182cec2d234ed0b227,
n 46 5 [165,9,72,67,90,26] 0x1fe3b234918259e1b691b6c3b9a76d48db8590c2d0c16761691a7685913b2034d4cdda66d55975,
n 46 5 [29,9,788,67,90,26] 0xcede76d39c34bfbb7283001de91b70bc8bba182c8691a7685913d76f351da6acdda66d55975,
n 46 4 [29,9,67,495,26] 0x41e5a9c8939b725a179177227682d234e07b7901aa03540c2c075,
n 46 5 [177,29,9,67,90,26] 0x1923c91a738690d85e45dd0c164348d3d48f3501a6acdc2d97541b2c3cdeb6a46dc2cd199b5,
n 46 5 [29,9,72,90,26,144] 0xc86d23ef361ced49b7370df731dafee16934e0b2185a182c861644e9a99b8259e453fa80da66d55975,
n 46 5 [29,9,72,67,26,408] 0x46364e439fecd0077b73066a46dcfb82d1b85e4bb82d234ed0b22703547754d4cdda66d55975,
n 46 5 [530,29,9,72,67,26] 0x25369691ed9a91b70b2182d234ed0b227a8eea9a99bb4cdaab2eac86d336d7dbad0c2d0c0753b,
n 46 6 [29,9,72,67,90,26] 0x3eecb4bfc464b9f64fb88d2c328cb7dec34b200067b5765bcf641f600077946cb1f75b429ccd2330a7692162343c90c4616ca18ac2d1b82c7dd0dd628c9a32d85a4866859982cd4319d592c4788cb0decd44607d9350067d4519a05199aa0bcb436582ea43,
n 46 5 [29,9,72,67,26,375] 0x46369b0da6c6cccd19e60cd19b4fb82fac2f25dc16366ced0b227031daa3bad77546da66d55975]
def nb20 : Array Node := #[n 46 5 [82,9,72,67,26,91] 0x23577a86f20087999b56e60cd19b72c1750bc977058d9b3b42c89c0793b41725a66d330b430b3b,
n 46 5 [177,82,29,9,67,26] 0x1bc87385e4bb82c6cd9ea479ad77a8d85b2eb923c91921686168603833466d0b346668ccd33,
n 46 6 [82,29,9,72,67,26] 0x1b61cde536c31b65abb433fb207d86cce6c661b6a6c2c468792188c2d91461ba369858d90cd0b33059a8633ab20033d0e7ecd44628c019f5fb0dd4d028ccd505e5a1b2c175219f7640067b4bbd93ee23a30067a4fb86c0077814666eb059f7431582fac860fb,
n 46 4 [29,72,67,441,26] 0xbbe42d390e734e485b72830b430b35236e063b03542c06d9d206d01a27,
n 46 5 [81,29,72,67,26,91] 0x231b24369b4a273489f3066a46dc0793b82e91b48db513b513b4b3c17d61791771a7682c860b3b,
n 46 5 [29,494,72,67,26,91] 0x67db3926ce9b4a273489f3066a46dc46f92ee0b48d3b41689d5c9dc174b674b676a276a270b430b3b,
n 46 5 [29,9,72,67,91,144] 0x479fb270e6c39da336999a66d19b42f22ee85c2c019f0b9b1f7685913e4ed05c060087914fc7666d330b430b3b,
n 46 5 [239,29,9,72,67,26] 0xde70c6db9833466d0bc977058d9b3b42c89ea3bad77546da66d5597511e70c9699b4cc2c7dfac06775,
n 46 6 [29,9,72,67,26,91] 0x678db533c6d3f6492e7d237f6360af29b4227cda593351b401de6beccdd60ad92b5db72686ccd2330db4902370ada69eeb0b01743c90c05c2f20b2da1a7c903ee43342ccc166a18cc03eec9d8033cec2b3b250e7e1b2c379276363b343b9983b9a76663b05805643,
n 46 5 [29,9,72,67,492,26] 0x18646ca48f0d21b691b6fecdeb6a46dc2c8616860b21a469da1644f51dd40d51dd4cdda66d55975,
n 46 5 [165,81,29,72,67,26] 0x4918191ed23db35236e00ff3b2348da46da89da89c2c861634ed0590c1676ca46d236d44ed44e030b430b43,
n 46 6 [165,29,9,72,67,26] 0x961cd91a6d8601588cac0dda46686ccd2330db490b11a1e190c4617860b2da10bc903ee43342ccc166a18cc158033cecfb88cec90019e588f24ec6c7668773307734eccc760b00ac865600cfc9f7237d920033dc35e4fd86facdfb33519bd63311b80564301f7,
n 46 6 [29,72,67,289,26] 0x7dc2c7dd90fb9770fb8580fbb23ee00cf80fbd1a4007dd91f75d80fb82c007dc86fb367518d394689df634e03ee231f76407dc16003ee430519b3a8c69df66ce001de00a3227,
n 46 6 [81,29,72,67,26] 0xfb8033e1473600cf8fbb23eebb1d600fb0da8c928cdbbec91f765085e7623434f9db23ee2305186d464bec36001de00a32271f711875a188c7dd9007dc0053c014644fd686030eb0b018eb,
n 46 6 [29,9,67,26,141] 0x7d95e40fb4becd3ecdbbecd015a0c57f649c7dd06253803ec663eedb15a0c2b431f74183ec907dc1f66803ec6602b6d8ad063eedb07d86df648fb08dc005643,
n 46 6 [177,29,9,67,26] 0x15b22b618fbb23ee2315b2159771f764158eb007dc0562315b23ee237d92867fa86cb79f525f61b08dc005643007d86c3accc36fb244a7001590faccc061d6d018eb]
def nb21 : Array Node := #[n 46 5 [491,29,9,72,67,26] 0x9c873b73066a46dc2f25dc1691a7685913801ff903577481b4066616034311e1e43736933699b50c2d0c2d5,
n 46 6 [29,9,72,67,26,144] 0x7d807dd8601466746660fb056c303ed31cce6c6698ed4d85686568601f721743c32190b85b0c51a6c0fb90cd0b33059a8633036a3f81d4019ea92e7ea0600cf03057863b42279d81b0c51cdaa5befa81a6ea6819980cda99aa0b03430182ea43,
n 46 7 [29,9,72,67,26] 0x2b61d1cdb2c85f9b618ad915aefada01ecd1b4ffd762b668da1ba333268ccc3746d24ac2c465686c95a188cac2d92b0b2df5b08fc92b6a0796d46495a19aa31995859bd6863315b2e22f3b11b507ced91588d464b50bea1b6a37d495186dd66a8c66a335d6337582c56431582dd643,
n 47 6 [30,71,68,317,27] 0x55c0c2ae761573b0ab8180abb22ae00b780abd1940055d91575d80ab80c0055c76fb2c7518a39462ddf628e02aec8ab88c055c06002ae3b051963a8c51df658e0029e00a30b7,
n 47 4 [30,71,68,490,27] 0x63b032803fc35ca38a06d007fa0c0cec0cd28c385803fc5dc19c0c16b1ca16d058b7,
n 47 5 [82,30,71,68,27,92] 0x67a2ba8b28b7342dc8f6cd28c382c8d0cbb97a5eb45bb45ba43bc0766063b03147680c76033b,
n 47 5 [163,82,30,71,68,27] 0xb90423db98334a30e044f43c97a5eb45bb45b818ec0c51da031d80cec465e97ad16ed16e0b033b033b,
n 47 6 [82,30,71,68,27] 0xab802de1471600b78abb22aebb16600fb7546294661df628ab88d08de86ca11fd0c462aec828dd518afb740053c014616e2aec8599db22ae230055c003bc014616f66760b0b303058b3,
n 47 4 [8,71,85,92,140] 0x2c4c5dd1770586bb4a30e1362138f37db819451e4c0c19da7de03f6ed030b7,
n 47 5 [8,71,68,85,27,92] 0xc82e22ae862ef1298b948c9bfe57426c5a46db10e6a1b4a30f26060ce063b033b018eca28ed030b7,
n 47 5 [163,8,71,68,85,27] 0x44f21e4b90583dd6e50621cd4369461c0c760676031d9451da0616e230596262ed0b5193067,
n 47 5 [8,30,488,68,85,27] 0x11c191c1960dcca001fb60db60053ca30f18323890cb162ed0b62063b033b018eca28ed030b79303067,
n 47 4 [8,30,68,487,27] 0x360c8da58313730e2b42e0c8c16882d10b031d8185bb40651470b03067,
n 47 5 [179,8,30,68,85,27] 0x11e48f25cb995d8e48e20b2c58b818ec0cec063b28a3c981833a0da7be6d9b4a30e136206d0b7,
n 47 5 [8,30,71,85,27,140] 0x1974a2af161aed298735cdf721da001f96262e0b07937fe20b685b1032947018ec0cec063b030b79303067,
n 47 5 [8,30,71,68,27,246] 0xcf45230d7fb34029ed23db34a30e16890e25898bb42d895701827031d80ca28ed030b79303067]
def nb22 : Array Node := #[n 47 5 [569,8,30,71,68,27] 0x54595b98334a30f121c4b1317685b1031d80ca28ed030b7930306711ba58b6beecc17143033b033b,
n 47 6 [8,30,71,68,85,27] 0x55c46dd7f649fde232aec94e651a14fce6564101dabb4297b20fb00053ca36cffacda18e128218ed16223323fb284af11c5903ec58c0788a3340a3040d93b231db206233b0981827018ab9dacc518b46530328ecd03080cd3b08ed2607101a4ced1,
n 47 5 [8,30,71,68,27,405] 0xcf516ea2fa134123db34168590d121c78ba3d685b12ae03b3031d80fa58ed030b79303067,
n 47 5 [81,8,71,68,27,92] 0x197178ba46f6e1362d23db3416c981833818ec07d2c768185b82c8d0c5dc5685a1033b033b,
n 47 5 [179,81,8,30,68,27] 0x3b90d78e48e3c5e3d031d80fa58f26060ce47923c8a0b033b033b83341684d8819a09a1,
n 47 6 [81,8,30,71,68,27] 0xe9ce2f28b39f596aed0a9ec81f6e862c175a8b888c80e613f11c5914701e3f6ec4d028c10364ec8c76c8188c51bb46ab03e8ecd03080cd3b08ed2607101a4ced12ae23203b677c4655d9a380e52aee8014f028c10fb5980cab9d84c07663b,
n 47 5 [705,30,71,68,27,92] 0x5bd638a58e8b28b7342dc8f6cd28c383391a19772ac72ac768b768b70138ec065147680c76033b,
n 47 5 [8,30,71,68,92,140] 0x648fec5738b0d7682d09a1682d234317705bdb937fc8616840c760679c0c016f038b157680c76033b,
n 47 5 [234,8,30,71,68,27] 0x748dcfad23db3416c4871e2e8f5a16c40c7603e963b40c2de4c0c19d9237315a16841687103157b3,
n 47 6 [8,30,71,68,27,92] 0x407eb1e3fa5fb149fde5efdf40991a2d0abf165118546d00a79afb0acc0988c4c0dda466ba1282eb4500ab88d0e03a1826862984fdd42578a87d219a21c210e6a182004e09b66fd660602e76463b01703230194d08fe281571d9a061019a76080138267643,
n 47 5 [8,30,71,68,470,27] 0x1cf2232e5ccaeb7283fb36cda5187890e216890e262ed0b62063b033b018eca28ed030b79303067,
n 47 6 [163,8,30,71,68,27] 0x539c5e51673004d9135db726ba1282eb4502701d0cabb2862901cc8fe2a1f486688708439a86081b276e63b640dcc065342378a055c76681840669d82004e099d90c4e0391957cbec5203a74fc5fb76ccdfb0a8cdb304001380263b,
n 47 6 [8,30,68,27,142] 0x7d89e40fb2becd3ecc3becd009a0c27f64dc1f66803ec1009a0c26db1574183edd7d8a0fb3401f608aba0c133b04cec55db60fb1401570009c04ced1,
n 47 6 [179,8,30,68,27] 0x4d9099cc0026c84c462aecbec542a7c5d4297c457dba2aec82676099d8ab88c098b30055c00270133b4401f6e85985d0b3082c2cda0b05980c00263b,
n 47 5 [598,8,30,71,68,27] 0x148c35da47b669461c044f230b717285b4161031d80ca28ed030b70b019db2e646ec5942d0b513b033b03,
n 47 6 [8,30,71,68,27,140] 0x7d8055ce601461a3083ec099cc0fb4870c58290ed4585b66bc2e301d127f7c42e03858137321a157d0c2ce628e2d1429fc42d171342c20b362082676267601571e73b731d8f3819cc51a2c0ab8ecd03080cd3b08ec160710182ced1]
def nb23 : Array Node := #[n 47 7 [8,30,71,68,27] 0x1339d1c5b2b11f8b3984d909aeecd46decd1a587d7613668daed1845a30bb46d1426234f6fa1b2d96f431184d9518ad97f8bad98f88aa375666a8c1519ab3044c0d9133b11899db2260623130329d9b0efc5136c8794d462899d9aa3044c0cdb33b044cec1766068898182ecced1,
n 48 7 [19,226,42,20,21,22] 0x1676459d86002cec8b39cc16705992b3258b301676459d76059856649666dcb30d999ba16617459859e216743167642cf102cef61b02cf10d81678ba059d0dd02ce21c102cf104059c462cec816619c8b80a3c3600afbe0ac5e16619d560598675982b3719170ce080eb,
n 48 7 [18,226,42,20,21,22] 0x1676459d86002cec8b39cc1675992c3ad8c96b324059d91675d82cf6610dd9999366661b03ac043f66114eb30f66662859ea1673b0b39d859ea059ea1b02ce761b02ced6e8167aba059c3b82059ea080b3b22ce23059c015f7e0380a3da60eb142b867740158bd6600eeb04eb298f8570ce080b3,
n 48 7 [19,18,226,42,20,21,22] 0x961cde536c34b2539c5e516732e4525b1a4c64b2920b3b259d761c821b3348cc36124cdd094174cc52cec9673996764b39cc045c2ce59802b859c0eb042ce5982cec96711859c045ecda63ac5eb740562f1660d9803966016711967645993661b015f7c015fad562cdc7660d9b8ecc10167,
n 48 6 [18,42,20,133,21,22,235] 0x231b24369b4aad62ce3b2ce91b48db5d5963d5e46baad2f3142e3073060a46dccc119826716b0ce890d14b6721a24346ae21227,
n 48 5 [19,18,133,21,59,127] 0x156099a6afcc908db8b57b6133099a46d237b68d5c4289d149b384e3d126f56d658fc610b748da46d5067,
n 48 6 [19,18,20,133,21,22,59] 0xca426dc98312709984ce0f6e0f6d23691b0aacceae0c815eab4bcc588513a243452d9c86890d1abe308b735edc1b5a46d236ad5b5ac7067,
n 48 5 [19,95,42,133,21,22] 0x91ae1cfc9c089e35dc9db38061e11afb60a46dc32bf187646ba2979b174793c55710aefc6b8439ed9d221cf54646f0b70672c7,
n 48 6 [19,18,42,133,21,22,127] 0x194d5f99235c75c5ab1678b55748da46eac1198d720578291b73304cd077e8d5c4868a5b390d1218489eadacb1c2bbf1aed691b48dabc610b7067,
n 48 7 [19,18,42,20,133,21,22] 0x25873794db0d2c9676400678037d92ce231661bb324b3ab399d683ff39d5b22cc9b325d59200575d96683ef5d872086ccd2330d84933b3335983661598cd56b3055659c4468792188e3945a6f693db4e2921f5a1c42ba22ce1d687155bae286ab88038870843803c416b64b3419fb22cc96b1b3593661b000ae059b8ecc1598b71d76619dad1,
n 48 6 [19,18,42,20,21,235,221] 0x32462ce96986c91be8aeaac54bcc200e0b8c148db8043e30e891a18033fa69d3497a5e80708070e4ec016f5523691bab2d5978c3c61167,
n 48 7 [19,18,42,20,21,22,235] 0x11723c967c845d664d9a4022f94dd9cda5900aeab0037c022f9458f3972292d8d2632594908bacdc767c60117648baec3904366691986c2499ba1282e998a08b857430b38045f2434207a1c728b4ded27b69c5243163d4454376200e21c210e00f10402cec88b9d88b805bcec908bd992761b0057419faaceca3b71877083bb8cec10167,
n 48 6 [19,18,679,20,21,22] 0x59f2fef6649d2c9479c007f9000fc79cb91496c693192ca482cec9676d872086ccd2330d84933742505d33162db43c90db71ca2d37b49eda71490c58f51150dd8803a1848600f106ac877db07766adb0ee4d46d5243b86eaab6b29ad5752aae30ee107771d410167,
n 48 5 [19,767,42,20,21,22] 0x2721cfc9f355dc9d20187873060a46dc32bf187890d14a5c58ba3c9e289c31003ff35aeeab67af270873f8c216e19cd71,
n 48 6 [19,18,42,20,438,21,22] 0x4e475c46e794b4a5a5cf2aae9694b48a1cc18291b7330466099c4868a4d9db27e88574344861227003ff35577337a9ad535aa10b7067,
n 48 7 [19,18,680,42,20,21,22] 0x167ca6ece6d2c9479e2f28b1e72e4525b1a4c64b2920b3b259d761c821b3348cc36124cdd094174002cc9b34d859fad161676c8fa2c2ce2cc1b32ced92f00b3b20ae871ca2d37b49eda71490c58f51150dd88038870843803c410b382ba182ba18117007f967642cebbd46d52422f555b594d6aba95571845d662dc08b9d80167]
def nb24 : Array Node := #[n 48 6 [19,42,20,21,130,22,221] 0x328bd8b390cb3bde99b3e99187393d15d45ba2bba608e1007048f6c119823308043e30f57b0147aa3ba9daa3b574eaca58fc610b7,
n 48 5 [19,18,20,130,59,125] 0x8cc24e9c19984cc25d30470087c61fa2f74decd9c038489d12f4bd83574f8c216e13bf5493d594b1c028f,
n 48 6 [19,18,20,21,130,22,59] 0x3233099876e0f6e0ccc2661d38323bfe992010f987160c9bba2bba608e01c289cf707b6f68e9bdb672f4bde308b7547753b5476ae9d594b1c028f,
n 48 5 [18,96,42,20,130,22] 0x577007f8e7aee5007f8d72c715638b7007fc185bd771b70087c61ea3bab3756bbd4a11d516e662dc231e00ff1ce118f0672ac72ac710a7d138231f5367,
n 48 6 [19,18,42,20,130,22,125] 0x19274c59e6d41cba611c545ba2f4233047391dfc11984021f187d37b3670bafc73bda25e97a01c244e8b6f574ea3ba9daa3b2963f1842dc028f,
n 48 7 [19,18,42,20,21,130,22] 0x2ce23203f9711967674d8659a1abd87a6c8015ce7179459ccac901dd62f594080fa663eb08e569857659a1a3d761c83661598cecccc2cc2b319b4d66133742505d3315ec46407427788ded90022e0758af7d3d8a4071660d9803bd83564ec8c76cd446776677522ea8b38599dd5a6b3a9db4eaab6b29ad5751400203d980a3ea7b,
n 48 7 [19,18,42,20,21,22,221] 0xaf9232cf9022ed3797002b91a6c85c015dd62f59400ae468beb8b2918a4b63498c96524057b3007eb00e005711857037091821b3348cc36124cdd094174cc500b388c15d0c15c033e86d302ba13bda6869218a057eb150fa4300710e1087007002b9173b0b38015c8c76840f3ba88cec9a8daa49d86eaab6b29ad5752aae30ee107771d410167,
n 48 6 [19,18,482,20,21,22] 0x9217fef06fee42e016783000ffac9b960c525b1a4c64b2920b388cb3a0c246086ccd2330d84933742505d331622310f0610e238c1a2d37b49eda7148438b1ea2288776200e21c210e00f106a833b231da0ea233b26a36a92761baaadaca6b55d4aab8cec23b71d410167,
n 48 5 [18,702,42,20,21,22] 0xaee00ff5072803fc6b8b5dde62dc01ff0616f5dc6dc021f187a8eeacdd5aef535aa2dccc5b867007f872fc19ebb8231ee4e62e19c5ba270673d867,
n 48 6 [19,18,42,20,21,481,22] 0x670c8f0c8d41c92a2c5318a632848f6c119823308043e30e022791a27b44f7172731788489ea3bab68bd522e76a8eca58fc610b7067,
n 48 7 [19,446,18,42,20,21,22] 0x92179b234d90b8059c8d17d7165231496c693192ca482ce232ce06e12304366691986c2499ba1282e998a0ae044f2ce2316745a6f693db4c3af93c7a88a0578803815dd689e208b3e459d669b0b3b697d361671d62f5a2c2cf6659ecc2cfd659db49e015d0c02ce231173ba88cec9a8daa49d86eaab6b29ad5752aae30ee107771d41002ce22e7622e76167,
n 48 5 [480,19,18,20,22,59] 0x64ae8b0626f1e344e890e2e4e62fc604af16ea8ed529638231e0f1a449e0c92f4969c59b935,
n 48 6 [19,18,20,21,22,59,479] 0x2cdb51e4d9a78cdb930624e57457458326e2a5e7121a24344868a4d9dc9cc5d5e33b16f063bdb48d99bd594b1ce05f,
n 48 6 [19,18,80,20,21,22,59] 0xca78cdb930624e57458326e2a5e60edc1edc18da46d3d2f4b121a2434526cee4e62f121c68bf1abb7075aeea8dd596aca3b067,
n 48 5 [477,19,18,21,22,59] 0x23f3010fe0779c1893c4043e89d121a3e601878bcfe2dd51dd55dccdc19cc3ba51378317cc6cac5c5895565,
n 48 6 [19,18,20,21,22,59,513] 0x3ad21b24364c1893b1a7c5eb2ba2c1937152f34403a1a27db21c1e9a4d9cbd317a8ed51daa3baabb99bd594b1c9b2f]
def nb25 : Array Node := #[n 48 6 [19,79,18,20,21,22,59] 0x11a4364c189395d160c9b8a9799203c03a307b68a74e3c9d1e8307b707b63691b4f4bd290ea3b54775577337ab296386754775,
n 48 5 [19,18,21,105,59,127] 0x660998ac706126e1aec696f33309984963460e2122709c7a24de2967cf535aa10b70b6faa4dd2d53b067,
n 48 5 [19,18,20,105,59,125] 0x1198494b8309270e74b637984cc2662c52df3a212270a57a249d8d1434b576f8c216e13bf5493d4d75067,
n 48 5 [19,18,20,21,509,22] 0x15984dbc18e71b709984c3c186b8043e118736ef3890d10a2744db9f3f27450ea3b54216f5dd51d987627067,
n 48 5 [475,19,18,20,21,22] 0x95f0624e021f8326e010f812bde7121a204af367195fa2021fa8eead69f54095e2f3f963833b98233098704043e44f105c61,
n 48 6 [19,18,20,21,105,22,59] 0x1904869e16d5f96783f2f066613325c1901bd2c909984c706515f63152d8fce2144e890e286890d2cf9d8d143e308b7547753b5476a8ecd75067,
n 48 5 [308,19,18,20,21,59] 0x484db8266133082798d310a274526cec68937e3085babb99bd4d7506709984cc962937638bdc5eceea775,
n 48 6 [19,18,20,21,59,127] 0x334186cc14199acd2875f4a5c192de5d30648cc6c21b19a410b3800000df26e4b3aca2be4b26e48037db718345b675c401d0c243007885169bda4f6d30eb09c7c44ddd7143137aa0daf6cd683aedaae33b08edc7504ec9a8daa49d86c02b9ac815ed751370167,
n 48 5 [19,95,20,21,22,59] 0x113d2136e4bfba432bf30ee4fb64ddc9d20187c51385121a294b8b174793f1845baa3bad7755b3d7938439e19cd71,
n 48 6 [19,18,20,21,22,59,127] 0xcc133419cd24b2426dc97f748a133099967001f9374b4a5a4cc7e885788513a243452d9c868a1d4d6a845baa3baabb99bd4d75067,
n 48 5 [19,18,20,21,307,59] 0x3309984cc266124021f30e298c531962144e89ed13dc5c9cc5f8c216f06aed84efd524f5652c7067,
n 48 6 [301,19,18,20,21,59] 0x24663610d8cd20941e99ba094cc525b1a4c64b293100743090c01e2145a6f693db4e29218b1ea22a1bb5719d8476e3a82764d46d524ec37555b594d6aba8a16701d6837f70b3a347dfde0c9eb2ce4de0ca8321edc5b64383476c77075418ef6d5,
n 48 5 [19,166,20,21,22,59] 0x89e90d930624fc9dd7278326ee4e900c3c89c2890d148dc58ba3c9f8c22dd51dd55dccdeaf938439e19cd71,
n 48 6 [19,18,20,21,22,59,552] 0x1d690d921b260c49c50f4c3f60c9bba94beb5b7d10af121a2434526ce31e262f535aa116ea8eeaaee66f57d2c7067,
n 48 6 [472,19,18,20,21,22,59] 0xe690d930624e021f08b0600df152f3890d121a29367e4e8a1f1845baa3baabb99bd4ac4e0ce3383599671b48da5d438a1c4eea775,
n 48 5 [330,19,18,20,21,59] 0x6613308043e30e0827a5962144e8a59f3b9398bf1842dd2d524f5652c70673309984924e96c6838a1c6ad756b]
def nb26 : Array Node := #[n 48 6 [19,18,20,21,59,125] 0x1661670001e5d0ede503cbc18a0f4cdd04a3316649cc6406f632893c5b6f7067b6dc60d100743090c01e2081173d91dfdee249c862c7a88a86ef9741d76d5419675719d8476e30b309dfd449d6753b127aaadaca6b55d450167,
n 48 5 [18,96,20,21,22,59] 0x1ff5dc5b9b7577831270087cc38a001f8b5dde7516e66a8eeacdd5aef53594338b744e0cf066d5f067aee08c7b9398b8673d867,
n 48 6 [19,18,20,21,22,59,125] 0x466141b0c93309984b3ff724e53194021f30e28007e298cb13da2144e890d13dc5c9cc5d0efea917e308b7547753b547652c7067,
n 48 5 [19,18,20,252,21,59] 0x2426dc133099a5a52d2133099a5a52d22c4289d149b3eda306138f449bf1842dd5dccdea6b54d75067,
n 48 6 [362,19,18,20,21,59] 0x48cc6c21b19a41283d337412998a4b63498c96526200e86121803c428b4ded27b69c5243163d4454376ae33b08edc7504ec9a8daa49d86eaab6b29ad575142ce00b32ce49e0d283000fc2ce85ff000fe0ca8321edc5b64383476c77075418ef6d5,
n 48 5 [18,196,20,21,22,59] 0x1ff5df8cdbabbc189395d160c9b8b5dde616e66a8eeacdd5aee58fd2867e344e0ce43067aee08c7b9398b8673d867,
n 48 6 [19,18,20,21,22,59,664] 0x2cc9331b36e370624e57457458326e298cb13da26689d121a2366cee4e62edaef548bd476a8eea29ea66f5652c7067,
n 48 6 [770,19,18,20,21,22,59] 0xc30257999306f2e57458326e2a5e713344e890d149f3b9398bd476a8eeb5dd51d94b1c3381661be97a5438a1c4eea775,
n 48 7 [19,18,20,21,22,59] 0x59b5e7d233b31b05af5e3633b34822ce863f4d9ff741a18bffb9787c938b3a0daf7e507afa336beff41eb28cc59d0bbe5eb001fa0d0b9e003f42cf93716741acc97d6c64a163d8c96b3258fdf10070ae860b623d0c01c2bc411676d8574341857436d8b3a0c01174347bdb4c2bc49eb43142bc5deb88a15d0dd6d87d5c645cec16d7f9db8c8bd41167419173b6d9173b418b3b6eccec922f50dd9d4922e761b0015d07ded6ab22f5140167,
n 48 7 [19,18,42,20,21,22,59] 0xb34d9a5661bb31b59936699bbb4dd9d074aecbd6575ba1157bac5eb2c5dda2faeab96ec525b1a4c64b29201675d81661bb326cc363add2cfadd2ce3d71430ae43eb438857440dd0eec8606f1bb45a6f693db4e29218b1ea22a1ba2cc2b8877580d7e215e35b3a9d9171dd99dd48baabb3b06e3b5dd40dcec9a8daa49d86eaab6b29ad5616750ee45c3bacc071f522f50167,
n 48 6 [19,18,20,21,22,59] 0x2cd2331b086c66904167837f7b324e941941e99ba094660b3c18007fd64dcb06292d8d263259498803a1848600f10a2db438321b6e3068b4ded27b69c5243163d4454376ae33b08edc750aa833bdb1da0eadb3b26a36a92761baaadaca6b55d450167,
n 48 7 [360,19,18,20,21,22] 0x59d86167fdd862cec8b39cc3ac007e73167641664acc962cc59c4615d0d90ae862316764011759b4c0ebe4e15e2e9d710ae86e8b3b245cec4645ced902cebb917a86cb3a9173b0d80ae166d6ab22f5141670b34017d9c1816615992599b72cc36666e85985d0b30d9842cc03d9a2702cc259f19662dc45d5,
n 48 7 [485,19,18,42,20,21,22] 0x2cf769bb3a0e0167bb45f5d572dd8a4b63498c960b32cebb16704366691986c2499ba1282e998b103743bb2181bc6ed169bda4f6d38a4862c7a88a86ec401c438421c01e20d576760dc76bba81b9d9351b5493b0dd556d6535aaea555c61dc20eee3a82167000b326cd361671d62f5a2c2cf6659d005e02b90c2ce15c8608b8ec2ce45c76167,
n 48 6 [309,19,18,20,21,22] 0x95ec398f0698ec30257a0c043e7390f0690e73010fc18043e4b63025798c96021f012be2db438321b6e3068b4dec095e7b69c4095e430c788087d10c7430087ea833bdb1da0eadb3b0a7a812bd50a73b012beaab6b010f9ad563aecc33d5109cc869e83f2e730c1824b3302578cc961012bcccc61010f8263330087c2880743007442860abc676e35423b,
n 48 6 [309,19,18,20,21,105,22] 0x738373834b831d7012bd8e0dcd8c021f4b63f3890e286890d2cf9d8d143a8eea76a8ed51d9aea0ce18373096633099826644f105c61,
n 48 6 [19,18,42,21,105,22,127] 0x322b18b3c586bb1a5bcd2dcc75c9330466e6515f0c8708007e119858d180f121c50d121a5be744244f535aa3ba9daa3b547610b7067]
def nb27 : Array Node := #[n 48 6 [19,18,42,20,105,22,125] 0x19252c59e6c39d2d8de60aa79d7631423304eb901bc331c2fee66099c52df3a2438a1a243448612274b56cea3ba9daa3b35aa10b7067,
n 48 6 [536,19,18,42,20,21,22] 0x969b4b6345b1a5b1bcc3983046613304ce243452cf9d8d1218489ea3baa5aa3b35aa10b7067399297362b1c584869e1b38a1c50ea7753b,
n 48 7 [19,18,42,20,21,105,22] 0x2ce736bb7b3e5ce659d94b61966884f61a5b20eb63399d6807f39b1b201660eb0aecb342c7aec2cb5bbecdaf1eb306cc216613325acccc24b33b3330b1836613331c4468792188e2ca1f5a1c42ba3d71430ae862cd2cf7d6f9e2964331c603a2634380e4300710e1087007883564ec8c76cd44677667750aead9d4ec8b8ec96b35496b31dd9d5ad8cd76789eac6ab8c3b841ddc63aecc33d51,
n 48 6 [19,95,42,20,21,22] 0x490bcd8113d3642e90113f939ce2c089e8b39f270227b9392d8d26325f2724206e75998fc0dc2044f04d9d13a489cd9c24a270c70f270431d13b93c4e686044f219ce2044f4496f693d92e2921a2e3c9d145a1b93c4110e89c21c18913d479cec089e3b1e7a8089e764d5b3aa49d9b3805735a0efc439f5e4eab8c3b841ddc750aa2ced71358b3d51,
n 48 6 [308,19,18,42,20,21,22] 0x973c34b1a2d8c209e63485cd0ebe0a46dccc133890d149b3b1a2430913d4775577337a9ad5085b833b2e7864b162d8c2661338bdc5eceea775,
n 48 7 [19,18,42,20,21,22,127] 0xeb4b7afd297664b7974d99272f36e69b39749cc02ce73075c592ceb403f92e2c933eb330d982115799acc3d613ad0b9fd6859f0b9821b3348cc36124cd21c3160a4380037dbd5f10ae8f5c4eb8f5c50dcc87d68717345a6f693db4c3ad0e28b75c50d17100710e10870078820570001be45d51e73b731d8f3d4e6764d46d524ec36015cd683ff6bac5aae30ee107771d410167,
n 48 6 [19,18,697,20,21,22] 0x9397fef06fee72e94194e721e0d21ce65831496c693192ca482ce732ce830b9821b3348cc36124cdd094174cc58b6d0e0c86db8c1a2d37b49eda71490c58f51150dd8803a1848600f106a833bdb1da0eadb3b26a36a92761baaadaca6b55d4aab8cec23b71d410167,
n 48 5 [18,688,42,20,21,22] 0xaee00ff0e72803fc6b8b5dde62dc01ff0616f5dc6dc021f187a8eeacdd5aef535aa2dccc5b867007f872fc19ebb8231ee4e62e19c5ba270673d867,
n 48 6 [19,18,42,20,21,307,22] 0xce1b9e1b9873920c07b98a6314c650b9a347c119823308043e30f121a27b44f7172731788489ea3bab5d7d522e76a8eca58fc610b7067,
n 48 7 [301,19,18,42,20,21,22] 0x93979b734d9cba4e675967398b38a4b63498c9652416739967eb42ef85cc10d99a4661b09266e84a0ba66282ce73057438b9a2d37b49eda71490c58f51150dd88038870843803c41a8f39db98ec79ea733b26a36a92761baaadaca6b55d4aab8c3b841ddc75040167c8b3acd361676b8fa6c2cfd659e2c59d6659ecc2cfd659dae7e02b90c2ce15c8608b8ec2ce45c76167,
n 48 6 [18,96,42,20,21,22] 0xaeec39b007fa6d875dc00ff28f3c5803fd163ce5007f8a4b63aee6325955dc5baecb343bfaec5b803fc2dc29ccebb8cc29c5babb999638b7285b963998b5619d803fc76c3a801fe769bad77553676aef531b594d663a9551987716e0ee33a85b86721743007f90c85c33801fe045cf68b6f08c7867aee431433ac7067150cb1c3380388716e10e00e19c5b8338b3bdd4f62ce19d5,
n 48 6 [330,19,18,42,20,21,22] 0x25b98738301ee650413d2ca17343b7823308043e30f121a2967cee4e62f10913d47754b547652c7e3085b833b386e64cda598ccc2661438a1c6ad756b,
n 48 7 [19,18,42,20,21,22,125] 0x2cc02cec305995aefe503cbf58a72f17868b3972b0c59cd98d109ec654d86cc2b319d999acc1b30966862fb32f0f870c14c7339b19a63853666e84a0ba662845c0f2e15d121743c32190bc586045cf686af7b8cd90c58f51150dd8803887084380387976b87d48bab6752ceb6753bc31dd99d8599dd536b3a9da6eaab6b29ad5752aae30ee107771d410167,
n 48 6 [19,18,568,20,21,22] 0x961cc7834c761a5065397001fc18007e72e5831496c693192ca482cec32ce830e1821b3348cc36124cdd094174cc58b6d0e0c86db8c1a2d37b49eda71490c58f51150dd8803a1848600f106a833bdb1da0eadb3b26a36a92761baaadaca6b55d4aab8cec23b71d410167,
n 48 5 [19,553,42,20,21,22] 0x12044f0e7e4e044f1aee4e900c3c2044fdb05236e195f8c3c4868a52e2c5d1e4f144e18d4775aeeab67af270873f8c216e19cd71,
n 48 6 [19,18,42,20,252,21,22] 0x9731d765cf0d2d2969738b0d74b4a5a450b9a17fc148db99823304ce2434526ced60f442ba1a2430913d4775577337a9ad535aa10b7067]
def nb28 : Array Node := #[n 48 7 [362,19,18,42,20,21,22] 0x16659d860167c3459cb970c525b1a4c64b2920b3b0cb3d9a18fc386086ccd2330d84933742505d3316242e8786432178e1a2d37b49eda71490c58f51150dd88038870843803c41059d8622e775619d9351b5493b0dd556d6535aaea555c61dc20eee3a8216700599679b16775a2c2ced8ef45859c59836659db1fe02b90c2ce15c8608b8ec2ce45c76167,
n 48 8 [19,18,42,20,21,22] 0x1987e961d9cdb2abdf9b61d9a5955f794e7d716cb03fe2ce7d6565664beb6325b01ec64b5992d81f0aeecdb05ecb60fd89bebbb30b36610dd9999366661bb3093d666ed9845eb0bb66662b70fe223eb4365b0be8623eb8b2b369f5bd92d86f7b69acc9eb4317ae2ef5c45eb43756600fd621c1eb10e00eb305b0ff566ccec46ae0f3b66cea23b33b26cea1bb3a9366761b75aaecdac56bffb5aaecea2d9d5c7661dc1b30eee3b3a82d8af6c5fb0afc33d9d51,
n 49 7 [18,28,40,34,41,36] 0x13ad81388c04e39c04eb6004e23027398001396c09d1b847000271181381b8001396c09c36013811b8a46ee8011b88c09c05c0009c3604e5b009c08dc52372981661645feb8259fd722e051f0404f101383fbc04e860278809e204e5b013b67013c413a18a009e2280278803802710e00e013802b,
n 49 7 [18,1,40,34,41,36] 0x13ad81388c04e39c04eb6004e23027398001396c09d1b847000271181381b8001396c09c36013811b8a46ee8011b9cc09c460004e1b0272d804e046ee91b8a11b815fd7040ac0a3e0809c0c04f05c09c460270301381809f2c04f960270304e062804e46e28027cb007004e0600e0138ac13c4027,
n 49 7 [18,28,1,40,34,41,36] 0x16d8736469b61ad88ca738b23459cc004eb66346e11c004e2304e06ed23343666b6330db56cd742505d68a0139cc1388c004e1b04e5b013846eea371446e2cc10acb3009c4609c05c004e1b04e5b013846e2a37298b336cc1b336cc1009c4609c05c1388c1380b827698272d82769846e2809d1b8a0271666d980380027,
n 49 6 [1,40,89,204,41,36] 0x16d8736469b618056232b03728e231665bb30d9472d8180bc872348701703230196f2c6d965b0002cc1588cac0dc246086d83ad98386c25b11b800022af888d0dcc86238b9a25b7b1b3d96e23643147895a228e86564301c7a880d0dd0ac438215c41,
n 49 5 [1,40,89,292,76,36] 0x28e4639c05c8c0b919479b28f36064605c0dd28e0600afb48c1b9a0b46606d2717c487128e890d1437d7032185b1,
n 49 6 [1,40,34,89,292,41,36] 0x2d918e70172302e46b736b736064605c0636b606cb28e46e628eb6660f0b3691837356c6da330359b416c48688dad90d1437d70321c42e6f685b1,
n 49 5 [1,40,89,76,324,36] 0x6e460dc8c6c8d41c51c0c8d05c059848c1b84d1b0ff7030402bf121c50d121c4d9df5c0c861227,
n 49 5 [359,1,40,89,76,36] 0xd91a838191c1701802be06d236db54fc6da0668057e2438e9c4d9df5c0c8610f13ae4675c8c51c02be06015f0306287143,
n 49 4 [217,1,89,76,36] 0x147db12703db02e0616e51c0e24389474428be0b03436ed81734168057cd0389a1,
n 49 5 [1,40,89,76,219,36] 0x172302e4651c8ceb9470d8057c8c0b8057c2cda46db2abf9b66d05b81cd00afc4871434486890d12185b1,
n 49 6 [1,40,89,76,36] 0x1588c563ae002b118ac05c8dc4602cc593e015f14700678186c056231581b91b88cb71ed0dd98451cee9e10dd9b451c00cf01d9b4015f3307b407666600af91b88c2b07f78568646e3ae05710d815a186c023702b432b4302b10e0815c41,
n 49 6 [1,40,89,41,76,36] 0x2b11959cc02b1195b0c000ac465602e062300016600cf658b27c02be5982b119581bb48cdb3684a3836610b36acccd6666b369980db96680ccd97111a1b990c47139a18a3c4ad1147432b430ac5cde56da3f0ae2564301c413a2034302789a21c210e6c41,
n 49 5 [217,1,34,89,41,36] 0xb7b624e07b605c06cb0328fb6e628eb6557f28e16f121a2145f5b882c0c8710b9bdbb605cd0a2fadb72cd03682d89a1,
n 49 6 [1,40,34,89,41,219,36] 0x2e4605c8d6c8c75c37964605f2c06b7976651c8dcca3966b62c9f28e63691b6d577e6d9b466d33372da0b62438a1a2433dc72d121c42e6f685b1]
def nb29 : Array Node := #[n 49 7 [1,40,34,89,41,36] 0x1588c56c3001588c5602e46e235996c019f961b54b7e596d661b46e51ce62b118ace68dca388caca39594702b411795a0a7d1b9472d8b3001588c5606e46e23b3686eccccb766661bb3696c00cf01d9b596e32f680ecccd9602b14715990bc246e28e46e230ac1fde15a191b9cc0adec3605710d8046e05686568646e28e15c42b88562e6f02b10e0815c41,
n 49 5 [210,1,40,89,76,36] 0x29919d75303234170237d4c0da47b6682d033423c487153450df5c0c8616c4eb919d72314708e0600af85a16c50c051f,
n 49 6 [28,1,40,89,76,36] 0x298ebcd91a6c75c02b119580b84711800b3056232b0376919a1b0a9821b694ccecf03b4239b66d33047888d0ceb90c4711d74329c46d129a18d90c11e209d1047432b219a21c210e6c41056232b01746e23413f94cb3164f94cb311b8b336cc1b336cc10237,
n 49 7 [28,1,40,34,89,41,36] 0xb6c39b234db0c02b119580b827118b30dd996c1386d4ce656232b39a99194cad4c2bb32b2dafa996c22e01588cac0dda46686ccd6c661b696ccecccd666d9b4b3056a60d985a53888d0dcc86238b9a25b7b1b3d96e21b02370ad0cac865315a2531590cd10e1087362082b119580b8b32dd986eccb7661b011b94c0b336cc1b336cc10237,
n 49 7 [570,1,40,34,41,36] 0x2b118ad8646e2346e539a378b11a378b39a37288caca56502b632b00af800ac462b03702cdab32d9666659b405628add237148dc461583fbc2b4323739815bd86c0ae21b237142b0ce15c48ddd02b10e0815c4101588c5602e05981917cb0d9679645c0c362bb328e0b3348b81825981917cb040237,
n 49 5 [1,34,41,86,75,357] 0x4d080da16846cb6d336e5ad927294c5698714a6298cb13da216c40f6fcb44f71067317,
n 49 5 [1,34,41,86,75,396] 0xb32d998d8143f2c0f2c0cae8ae8a0651c5319627b44cc89df5c0d11b367067317,
n 49 5 [356,1,34,41,86,75] 0xcb01e58517ccd6f2c0f2c0cae8a0651c55b047899913beb81a27b883398b9a079607961be97a504e7c4139f1,
n 49 4 [224,1,34,86,75] 0x34079657452981b428bed8beb81c419cc5c16ad81e581e5a9954cad9cb71,
n 49 5 [1,34,41,86,75,220] 0x165b445c849e5b04eb61b68d96c0ca5315d14a62ad823c409cf4409cf8beb81a236b71067317,
n 49 6 [1,34,41,86,75] 0x2cc585e066917cb04c41eb63304e366a2bbc6c6609d6cd117658275b01a0b7d6d9609c6c06565040afa081594aca056a65651d1b940604e56502b632b08e005609cf040ae208004e05712b8815bd86c0ae21b237142b0ce15c48ddd,
n 49 6 [1,40,34,41,86,75] 0xcb4170322e03417cb22f96b766b63705c376636b682e36cb5b032db2c6c0652b2f60bba57d2c1714acaa606532b28e50314acac6b6632b08e52d8045c06598b0bc0645d9609c37665bb30d8272d82b14add46e2c505d0cac8682f12b880272180e256896dec6cf65b88d90c58f51150dd0acc9be5609cf0ae2571,
n 49 5 [224,1,40,34,36,86] 0xdca531516503372db05c849e697ad7d7034487106731768517db103cb03cb5b4d96caa6505ab6d9cb71,
n 49 6 [1,40,34,41,36,86,220] 0x2cd56fe5b04e365b035b4dad94a6294c5458ab608e081b445e0b8b0bcd5b1b34bd6c48717d703448688dadc419cc5da10f1,
n 49 6 [1,40,34,41,86,212] 0xd05f2c8bb2d05c04e011765cd81a6d96002782e632b632c1714e5d4c0ca672e501804f36632b630013c1719d999b60b82036e59a030b2da98e6736334c76cd9ae84a0bad16282ef6567b4170000013a6c2b8cd90c58f51150dd89a21c210e6c41,
n 49 6 [1,40,34,41,36,86,357] 0x1661bcb0275b4dad94a6294c5458a63284d04d060ba0b7cd199a518789ee207b7e5a24344f71067317685b1]
def nb30 : Array Node := #[n 49 7 [1,40,34,41,36,86] 0x5988bb2c13ad80d56beb6cb04e3603015a0b8279b45c7cd81594aca056a65651c02b2a378b4170ae2c09d05c09caca056c65611c09cb622e03b36b2d205ed0188bb2c05682e2b408f9813c09d05c09c3766665bb3330d81396c05628add23714002702b895c409d05c2b430ad0c2b8815bd86c0ae21b237142b0ce15c48ddd02b10e0815c41,
n 49 5 [80,1,34,41,86,75] 0x91db96b61b6e596c6cae8a53156c11da43880a3f9688dadc419cc5c1dbcb018dad8dadf4bd2a1c409cf,
n 49 6 [28,1,34,41,86,75] 0x59ad8cc6da1b19ad9a08bed96ecd6c6db6507ad7412b452b2a9ed94cad4cbb6295958d6cc65611ca5b89a861219b10401390db712b44b6f6367b2dc46c862c7a88a86e9b5fcd08b8b0bcd08b8009cb6117b32d8270d82b14aca68dc50027,
n 49 7 [28,1,40,34,41,36,86] 0x8b9181704e4608b8272dd9ad8d8271b05605d376736b602e52b2a9a372995a9815962c05c5716502e295958d6cc65611ca5b08baccdb368045c05caeccdffed02e686ccd6c661b6ad9ae84a0bad14009c2b895a202e2b2180b8ad12dbd8d9ecb711b218b1ea22a1bb134438421cd882002701702ccb6117b32d8270d82b14aca62ccd08bd99a1170027,
n 49 7 [232,1,40,34,41,36] 0x9d6d8609e6c4609e6d8609d6c4604e7346f162346f16730271181395940ad8cac23800ac462b0370271181386d665b2cccc09cb602b1456e91b8a04e230ac1fde15a18139cc0adec3605710d91b8a158670ae246ee815887040ae208aece0b81388c09cb645f2c3659e581386c05628aca60b3348b81825981917cb040027,
n 49 7 [12,28,1,40,34,41,36] 0x2db0e6c8d36c35b1194e716468b39948c52b2b1ad98cac238056232b037091821b335b1986c25b33742505d0562310ee610e232b398b30d85621c6c21c52b74ac510ee80acb3056232b01703230196f2c6d965b030d82b14aca616796060acc0f2c12bb3fae01581b9588c1381b8272d9170dd996c1386c15ba56280ac002cc0766cb22e03,
n 49 7 [30,28,1,40,34,41,36] 0xdb0e6c8d36c31b1194e716468b39948c52b2b18d98cad8c02b119581bb48cd0d99cd8cc36d9b35d094175a2bd88cace656237b3980ac1386cac57be9ec52b74598215bd820ac465602e06460322e079636cb22f96061b05629594c0cacb340c203372c10138056732b1180015ba562a37745983666845c0002722e0322ecb,
n 49 6 [28,1,40,204,76,36] 0x3a3af21c8d21c75c02b119581b84711800b3056232b037088c0008abc046e23433ae4311c475d0c31e3d4431d0fa43047895a208e86568615887042b8820ac465602e0646032de5f5965b03772ecc02be0611c07660616796060acc0f2c10237,
n 49 7 [28,1,40,34,204,41,36] 0x16d8736469b618056232b03704e231665bb30d8272df4e721c8d21ce7d2374afa15d99599b7c16601588cac0dc246086d83ad98386c25b011bba0b3888d0dcc86238b9a25b7b1b3d96e21b0ae25710ad0cac8618f1ea218e86e85621c10ae2082b119580b819180cb79636cb2d8186f2ecf2c0c8b80ecc0f2c8be582b74aeccc85e16796060acc0f2c10237,
n 49 5 [224,28,1,34,36,75] 0x2e5745db13768517da890e20ce62ed01b2f6c849e032a981beb82d5b127db2d954cad9cb7103cb03cb,
n 49 6 [28,1,34,41,36,75,220] 0x166a37f2d8275b0d96f6c49ca5315d176c9b8ab608f121a243448688dadc419cc5d96d11703db161780c6d6c06553037d7,
n 49 6 [80,28,1,34,41,36,75] 0xbad86cb7b624e5745db26e2ad823b486890d11b5b883398ba476b2f6cdaff96b6cb1b5328a38147c059ad8dadf4bd2a1c50e203,
n 49 6 [28,1,34,41,75,212] 0x166009d6c007970013ed98cad8cbb6283d6ba094d009c9398cad8ca24f16dbd959edb604e89a861219b1040271270ae249c862c7a88a86e804fb6cbb3cb036de59a061019b960804e24eb3cb0312705629594c0c50027,
n 49 5 [196,1,34,41,36,75] 0x2eb6d332ded8939477451f6c9b8a398ca382da890e24397adc419cc5c02cd960328fd037b037d7,
n 49 6 [28,1,34,41,36,75,396] 0x2ccb66636050f1bdb1272ba2ba2ed93714c6589ed13344e890d11b36706731755a780c8be580d97b68aef01b2c0651477d7,
n 49 6 [356,28,1,34,41,36,75] 0x30c28be665bdb7972ba2ed937156c11e26689d121a27b883398be580d97b6620f01b2c065147fae05986fa5e950e287103cb03cb]
def nb31 : Array Node := #[n 49 7 [28,1,34,41,36,75] 0xb355c7ad8cc138d9aab0f1b198275b34056db04ffdd031e49c0aca0815f4100aca8dc007edb0ac9b813b6c09caca056c65611c00ad0c102b88204edb0ad0c2b430ae2056f61b02b886c8dc50ac33857123775565f9669170305567e066917cb04056db159bffcc09e04edb0272d917cb0dd9e596c09c3602b145653237140027,
n 49 7 [28,1,40,34,41,36,75] 0x59add9ad8d8270dd98dad8275b0560dd376741d6c0dca565ea3774afa05658b03715d57283714acac6b6632b08e52d8009c0dc0b30dd996ecc3609cb60ac52b7405686568615c4ad10371590c0dc56896dec6cf65b88d90c58f51150dd0ac43958870ae2571cbb3cb0322e03b303cb22f960ac0dcaecd023e060dc065bcb1b6596c0c360ac52b29859e581917035981e5917cb0027,
n 49 7 [573,28,1,34,41,36] 0x4eb6c304ffdc4609ffbb0c13ad88c09ce68dc007e2346e003f3981388c09caca056c65611c09cb604e230ac1fde15a18139cc0adec3605710d91b8a158670ae246ee80ac462b0170271181396c8be586cb3cb0270d80ac51594c8dc5009c05767b604e230270daccb6599981396c05628add015d9840056888b80cb36acc0622ecb,
n 49 5 [217,28,1,34,76,36] 0x5bdb12708fb675c2394e2438ada2145f0187a28607b605c06cb030057caafe060b6ed8173413416c4d04d03,
n 49 6 [28,1,40,34,76,219,36] 0x172302e46b64675d6c3611c8ceb847166d236dab07cdb3682682d890e286890d121a2430b63964605f2c06b6b30057c593e11da1684051f,
n 49 6 [210,28,1,40,34,76,36] 0x16c8cebad847233ae11ca6d23db3413416c48715b4486890c2d88191a0b8a4fd6c0611d04fe06d0185f5ceb919d7230d84704e11d1b85a16c50e286cb,
n 49 5 [764,1,40,34,76,36] 0x5b82ea0e11e0b9d708e536c1706e682682d890e243979b380c3d14305b620705c1b81805980db1037d7,
n 49 6 [28,1,40,34,76,324,36] 0x372306e463646a0e5b08e4675c238b309183709a361fef81c108f121c50d121c4d9c061e890c244e064682eac3f01d981b2c0c015f3ba7b2c0617d7,
n 49 6 [359,28,1,40,34,76,36] 0xd91a83847233ae11dd691b6c28be36684708abe2438e9c4d9c061e890c21e2064705c06cb030057cb71e06d01e5beb9d7233ae465b08e09c23a3706287143cb03cb03,
n 49 7 [28,1,40,34,76,36] 0x5623158eb91b88d1b8471d71588c563ae8dc2388c59800ac462b03723711b6a7da1bb3096d58fe10dd9b4b602b0471599b7c246e08e46e230ac1fde15a191b8eb815c436056861b2370470ae215c42b4302b10e0815c4101588c5602e46e23562f8196ecf2c36ac4fcb2dd98186c05608e2b2dafa0a7c8dc11ecf2cdb30306cc0cdb3cb040237,
n 49 7 [28,1,40,34,41,76,36] 0x1588cace601588cad868dc46046ec6732b11959cd8c460166002b119581bb48cdb36acc1b30859b56666b33359b415b183661698e22343732188e2730ae25710ad0cad0c2b7b2b7b0ae25643318ad1318ac86688708439b1041588cac05c0c8c0766079645d97679616606b3cb59e5acc0c1598caecd045e06c6cb340c203372c10027,
n 49 7 [574,28,1,40,34,36] 0x4e3ae8de2c468de2c75c09c4602b118ac0dc005628add2371409c461583fbc2b430271d7237142b0ce15c48ddd02b10e0815c4101588c5602e002b1456530599a598196606b3040013adb0c13cd88c13cdb0c0576611c0b35b04e366acc6609d6cd15d98d802b059b2c13ad80d66cb04e3603,
n 49 7 [28,1,40,34,41,36,212] 0x4e4604e4604eb604eb609d8604f3604e39c02746e632b630013e1a2ce5c004f36632b630027598cecccc004ec304f66818f6e19a98e6736334c76cd9ae84a0bad140272b7b0ac004f86432170013a6c2b8cd90c58f51150dd89a21c210e6c41009c8bb2ecf2c004ec304f668b8f0013a6d6796069b05629594c0cacb340c203372c10027,
n 49 8 [28,1,40,34,41,36] 0x2b61d9cd88d539f36c31588caca732b8b1195c59ccaca2359b883ca56c65b54efb1aa9fc239594b62b037b3567788db9feacbf0371588ecda1bb3332dd99986ecda5b15bb66115595e17456295c4465686732b431195c4e65712db58fdec3656f65b5986cad0c52b8ba57114ad0dd2b89ab09f10e095887356608ac05ecd381e234c57b82bc05c5623b3032dd9e586ecf2cb766061b1594ecd591e2b53fd8dbe53158b67966d9818366066d9e582e2df61f7b8a7feb8ad1,
n 50 7 [19,28,39,38,37,35] 0x13a409d9013d07013a4009d902739800139204e4b000276409d760004e481386c02702372991bba0046ec81380b800139204e5b009c08ddd23729846e0f8e0be39a15c0a3e0809ea0273b0139d809ea02705b7809ea027a81396c13d556009dad56009eae3004e1ddc60138013,
n 50 7 [19,0,39,38,37,35] 0x13a409d9013d07013a4009d902739800139204e4b000276409d760004e481386c02702372991bba0046e73027640009c3604e4804e026051f7404febba027f5c1013028f820270b0139770276404e160270b0139a70272404e1609c2d56009e4d56009e4dc6009c2dc601384c13d4027]
def nb32 : Array Node := #[n 50 7 [19,28,0,39,38,37,35] 0x25873794db0d2ca99ce2f28b398009c904e4b0013b209d76dc9a1b3348cc36d49ae854c175a53009ce609d9001386c139202708ddd04c46e3e382099f1c027641380b8009c904e5b013846eea372988dc7c707e39a7c7009d904e02e09d904e02e09c904e5b04e4846eab013a37558f8ee3013fc77180027,
n 50 6 [0,39,38,88,216,35] 0x13644d7669d90b01798f94c70170bca4c69c2c2b82c69cf8ea6738bca2ce6a6c8f8e69ddebea98d3f526a6165349f41604d9135d99b204070599c98cc167c7337583a9983ba6653ab276e63b66a733b1a7a89aa34e76263b05d46d5059d86ea536be9aca7574130ee3304ea33,
n 50 5 [0,39,88,355,77,35] 0x29e46b80be40be54e2d4e2c2f205c17d530b49b73766a9f5a085b70381efc7607bf53ea98ec07bf3b7d70b3b31dfda07bf,
n 50 6 [0,39,38,37,88,355,35] 0x17c817c85e40b85a4cd3e70cd38eb53c86bc594d16530b5334e8b4f536e6eda085be3b4666a9f5b51dd4ed53b7d70b1dd42dff53e963b4cdb5,
n 50 5 [0,39,88,77,354,35] 0x2ef3779ee555ca617917701d61cdd84de84007e1726172607bf1d81efcec07bf1df4b1df5c2c7610b7,
n 50 5 [352,0,39,88,77,35] 0x1dcaab85e4bb82d2616dca0c109fd6859b2607bf1d81efeafa58efae163b07703dfb9e5cf253930b930b040f7e7607bf3b,
n 50 4 [207,0,88,77,35] 0x29c189b85c181705a4c2c0f7e3b03dfa98213d4c109e030b3b6c181734109ea6d93342c5b9a1,
n 50 5 [0,39,88,77,215,35] 0x2f902f953cb9a9bb27902f260b534076e506504f37e3b41684d9303df8ec0f7e7603df8ec07bf3b0147e4c7610b7,
n 50 6 [0,39,88,77,35] 0x26c84ce60013642602e04ec80eb173fc994e0385ba0136426bb02764b3fed77e384a68aff0bbf1da5340705fc76a4d169ed05fc70a4c09d904cec133b0273980981efdd0133b7400270133b133b0130ee080981efc1,
n 50 6 [0,39,38,88,77,35] 0x13644ce6009b22602e179058d3c9857498d385c070b026c899cc13b20407499d62e7f49c0705813644d76dc9bd6d09a707ac2d1a7082db26682c3ada1f8e17585bf1db564edcc76cd4e67634f5135469cec4cec013aa0b3b133b04c5bfe2607bf04ea26a9a1dc20ee6d41,
n 50 5 [207,0,38,37,88,35] 0x2e0c0b859a783c334e44ea70626f26172616a669ca09ea751dd406163ba85bfea6084f530427b60c0bb64cd0b68ccd0427a9b45b9a1,
n 50 6 [0,39,38,37,88,215,35] 0x2f902f993c81793059a7ce19a71d6a797353764d4d01cd38b9fd4db941aa5fcdf8e1364da333416d47753b54ec051f931dd42dff5335aa10b7,
n 50 7 [0,39,38,37,88,35] 0x9b21301702764139a76184d909b0c139a764758004d9099cc09d940749f5a982dc09ea69340705804c69c265c5f467f8004d909aec09d940705fc76a4d52bed05fc70a4c02634e134697998138d3f5b5df8e129f585df8ed29813b2099d8267604e730009c04cec4cec09c69c13a827504c5bfe026d6e809d5d0130ee0809d41,
n 50 5 [206,0,39,88,77,35] 0xa7973530bc8bb83e3ea616dcc19a0b42cd0d47755354edf5c2c7610b773cb9e5df30b4985a16d4ec07bf,
n 50 6 [28,0,39,88,77,35] 0xa6738bca2ce6009b22602fe6ca3729f9f5e653203813644d76dc9ae854c175a53101fccdeb685e7564edcc76cd4e67653af55299dba009d5799d898ecd0ee107736a0813644c05c13b26eef29901c5cfe5320381f1cd203f59bf1c10027,
n 50 7 [28,0,39,38,37,88,35] 0x26c8980b827656d8626c89b0d6d9002b9ce2f28b39a9b2203a3729f5a9f51bf40996c4fad199e009b226bb6b2203fc737ada1f8e1026b633eb336ad9ae854c175a53ab276e63b66a73002704cec4c765b09aa5b098eca6d7d3594ebd54d0ee107736a0813644c05c13b200272d81d653203f594c80ff1cd203f59bf1c10027]
def nb33 : Array Node := #[n 50 7 [575,0,39,38,37,35] 0x274b0c13cdb209e6d8609d2c804d9099cc0026484c9600136426bb000992130d81d6df8e1299d61f8ed29813b2099d8267604e730272413a82750270d809b5ba02757404c3b82027504026c84c05c027d669c0eb0b0af26e9d72615c2dd7c7342b8582758585793040027,
n 50 5 [0,38,37,87,78,258] 0xccd3305b42d93496c969b724b727d29b42d935326ea694b53a9ad5085b80a3f27502dbccdd4cd75,
n 50 5 [0,38,37,87,78,380] 0xeb486c90d921634e530f4047f261726ea52fb535aa10b77d70ba816de66f57d2c7,
n 50 5 [353,0,38,37,87,78] 0x1260b93486c90b1a70427854e4c2e4c2d4d2f3e3085bbeb85d40b6f3375335d4d0b930b931b48da5d04e7d4139f5,
n 50 4 [214,0,37,87,78] 0x341727e6dc0ef32d85b4109ed0427beb85d40b6f33768213daa617261726a7e6b6a6b1ca7d,
n 50 5 [0,38,37,87,78,237] 0x526d057496c90d925b0b267f94d1ba9bade94c2d4d2f3a8139ea8139f57d70ba816de66ea7d2c7,
n 50 6 [0,38,37,87,78] 0xeb191f859a15e4c11348cc04c6c660269134809ad899a704e905a1c7d4c146fd34b35fd051ba99a0ae9346ea60b45cfa9a4d1bf41601324264b001304e7820275040027013a89d409c904ea09d409c36026d6e809d5d,
n 50 6 [0,39,38,37,87,78] 0x498bb85857058bbc985793489a46cbb86c4c6d25dc9134ad8596c4cd3a416a7d6a7d2eeef5f54c5dfa93530b29a4fa0b02648992d4c9002b82ceb191f82c2ba4c0992261b04e4a3777aca7d6ea3729d45dcec4c762ef513a80271d82ea2753b26a36a92761ba94dafa6b29d5d04cc9be2609cf04ea275,
n 50 5 [214,0,39,37,35,87] 0xbbf32dbcd37e6166c9b4bb933fcdf36077d70b5477502dbccdda084f68213c2e4c2e4d4d1653f35b298213daa6b1ca7d,
n 50 6 [0,39,38,37,35,87,237] 0x3ad25b24b64a6d28e1f29a37e94c2d4d16534bcc10b682b977191f9a91b354fada8eeafae16a8eea05b799ba9f4b1da0ef5,
n 50 6 [0,39,38,37,87,231] 0xb177930ae93177011b9772589a5a4bb9272eb6165b397482c00ae938b0b45a4c46e04c91325808dcbb83d6168bb8416d933416149b4366691986da93521c3160a43b51751776b13358bbd44d5059db98ec175399d9351b5493b0d826d68b04eb16a9a1dc20ee6d41,
n 50 6 [0,39,38,37,35,87,258] 0x3ad25b24b64a6d2ec991ba9a2ca694b533334666c9b4bba2e7cd49b73416d4d750147e4d51dd40b6f3375335aa10b7,
n 50 7 [0,39,38,37,35,87] 0x3ac04d22690135b1334e009a413cd8bb8273609d22ee0ae9346ea60b5477a9a4d1bf41601317709a1e3e2c0026484c9604e482b82fada93547fb4160ae930098bb84d115e88bf000992130d8139246eef584a7d61748dca60013809d44ea04e2ee099d8267609d409c904ea09d409c36026d6e809d5d0130ee0809d41,
n 50 5 [79,0,38,37,87,78] 0x2576c9a4364c98d3a9bad9329ba979b47750147e4ea05b799ba9f4b1c18393058da46d3d53ea99dd409cf,
n 50 6 [28,0,38,37,87,78] 0x7c7360c283340ae9198db436334b49134adc196c4d6d2835307ad74153340578329f5a9f50604c91325a993534ec23b36a080271da0ea2753b26a36a92761ba94dafa6b29d5d440f9a057191f9a057000992265b04e4a3729815faca68ddd0027,
n 50 7 [28,0,39,38,37,35,87] 0x57c81704f9489a56c1396c4d6c04d33602e139b002ba3729f5a9f51bf40981745f5c5802648992d4c9015fe39bd6d002b80b89f5a1fbda05cd0d99a4661b6a4d742a60bad2980138275135405c263b01709d4ec9a8daa49d86ea536be9aca75eaa6877083b9b504004e02e75802648996c13928dca6057eb29a3777acd02bf59a0570027]
def nb34 : Array Node := #[n 50 7 [232,0,39,38,37,35] 0x9d2c304f36c8279b618274b201364267300099213258004d909aec0026484c3604e491bbaeb299d6123729813b2099d8267604e730272413a82750270d809b5ba02757404c3b8202750427d65dc0026484cb604e491b94c2bc9ba75c991bbaeb342b8582758585793040027,
n 50 7 [13,28,0,39,38,37,35] 0x4b0e6f29b61a595339c5e51673004c913258026c89aec3904366691986c2499ba15305d332989b21ddcc1dd91339877244c362648770d8eb74130eee804fe38204d913017004c9132d85a4165393ea4ca616ec9c07930b082e0385c9827c7004d7626c80261b13241386d1b94c2bbbd65346ee804c007c780e930ae0b,
n 50 7 [29,28,0,39,38,37,35] 0x961cde536c34b3d39c5e51673004c913258026c89aedb934366691986da935d0c582eb516d6c899cc4d96b398992d6366b244c3601303ac104dac1026c8980b802648996c2d20b0ae1727d49857930b764cd0b082cd930446e0099cc4d9004c3626480137c7340afd66815c002370ae0b0ae93,
n 50 6 [28,0,39,216,77,35] 0x14ce7179459cc013644d77e6ca3777cd4de6e9f1c09b226bbc0ec80043ef8009d93b731db35399d94ebd54a677d1dbcea26abccec4cec130eec0e09d581c09b22602e1790594e4fa932985ba3e3f982fac2c0f8ec0eeb0b936070027,
n 50 7 [28,0,39,38,37,216,35] 0x26c89aec13b236c398f94c76187c748d8274a99ce2f28b39a9b23e3a3777afaa68dd4c0986c4fad0f7e009b226bb3364004e1b7c73304ccdd60ea660ee9994eac9db98ed9a9cc13a89d4133b131d853d46d50a73b0dd4a6d7d3594eae8261dc6609d46604d9130170b647c70ae0beb0b930af2604c3627d68d2f0b1b0594e4fa932985ba3e38cdd61726330027,
n 50 5 [214,28,0,37,35,78] 0x2fe6dc0ef38312768213daa8eea05b799bb4169383267f82fcd6c2df5da084f6a989bc194fcd6d4d6394dd930b93,
n 50 6 [28,0,38,37,35,78,237] 0xeb496c90d930624eaadf29a375374a7064dca6979d476a8ed51dd40b6f33753e963a4da0ae1706323f05a56c17d530b7d7,
n 50 6 [79,28,0,38,37,35,78] 0x5d21b260c49d4dd29c193729a5e6d1daa3ba816de66ea7d2c74aed49c1a207d2691a75349f4051f060fe3c1813a46d3d53ea99dd4eea0b,
n 50 6 [28,0,38,37,78,231] 0x1a830fc705060237832589a5a60c9198db4363349a027000001be04c9132593726a836b1335a0ea26a9a7611d9b504ec9a8daa49d86c136b13704c046f0693eb930b41c99a161059b260813244cb6164846e26eeb930b1370027,
n 50 5 [166,0,38,37,35,78] 0x2e69c3634f0624ea6d094e0c9b94cd3a5a980daa8eea05b799b9155ea603ac1669c6c16930b6b0b7d7,
n 50 6 [28,0,38,37,35,78,380] 0x1d690d921b260c49ca61e808ffb064ddd4a5f6a6b5422dd51dd40b6f337abe963b2b7c1615e4c1693832cd782d269c16930b7d7,
n 50 6 [353,28,0,38,37,35,78] 0x73486c983127042784a70600df29a5e7c6116ea8eea05b799ba99aeb260b49c1a1c7c16934e0b4985beb9b07f1e0c09d236974eea7750b930b93,
n 50 7 [28,0,38,37,35,78] 0x75809a4660263633004d209ffba0c1324e09d283554fa9828dfa6aaabfa0a3753340268309a0bfc9b8004c90992c004cec1013a8204e8304cec133b04ea04e4827504ea04e1b0136b7404eaeaaafe4cd0ae160aab3c2cd0af260804d061343f7a22fc0026484cb604e491b94c2bc9bbd72653237740027,
n 50 7 [28,0,39,38,37,35,78] 0x1f1d22691b04e1b131b0134cdaec2741d2bb53eb53ea3777afaa68dd4c09dda2faeab802648992d4c90013aeceb004c9130d827251bbbd653eb751b94c133b133b04ea26aaec263b5d84ea764d46d524ec37529b5f4d653aba09877130ee09d44eb27d7261615c17d6172615e4c09aec4fad115e00992265b0b482ca727d4994c2dd75c9858570b7585c9857930027,
n 50 7 [576,28,0,38,37,35] 0x274b0c13ff76413ff7618274b201364267300099213258139204ec82676099d8139cc09c904ea09d409c36026d6e809d5d009b213017000992132d8139246e530af26e9d72646ee804e013eb83000992130d8139246eefc7094ceb091b94c27d610009aa0ae0bf8ed49bac160ae93,
n 50 5 [207,28,0,37,77,35] 0x14e0c4dfce0c75cb751dd54c109ea6084ff354ec2e0c0b82d260bf328278580db0605cd0427a9b581fcda2dcd04d0b]
def nb35 : Array Node := #[n 50 6 [28,0,39,37,77,215,35] 0x5f205f2a79735377cf23ae3adb941aaa3cdf8ed04df3607a8eea76a8ed51daa3b085bc9e40bc982d4d01e4fcc5cfe930b64c051f,
n 50 6 [206,28,0,39,37,77,35] 0xa797353f3c8eb96db98334137cd81ea3baa9aa3b547610b70bc8bb87c7d4c17e66eef0b682c2faee7973cbbe68dfcc1385a16d4eea7693,
n 50 5 [610,0,39,37,77,35] 0x29977557f32ee3ae5b6977bb34137cd81ea3ba9155e58fe6a9d80c2dc2cbbdd85807582db50b7d7,
n 50 6 [28,0,39,37,77,354,35] 0xbbcdde7b955729f9e475c7587376137a1001f87cd81ea3ba9daa3be963f9aa3b085b85e45dd53de0b80e169305f9a2bfd260b937d7,
n 50 6 [352,28,0,39,37,77,35] 0xee555fcf23ae1b6e506084fe9be643efd4775abe963f9aa3b077a85e4bb82d260bf32cff85b41726faee7973c94fcd1bf982706a7753b930b930b,
n 50 7 [28,0,39,37,77,35] 0x136426730276413f98045e1364133ae09fcd91d600136426bb02765547ed77e384a6dd2f0bbf1da53009bcc2687bfc0e04ef302764133b04cec09ce602757404cedd02779827504ea099d8098770404ea0804d90980b813b2aa4f0b29c07937554bf265380e16e804de6134667a33fc09de6f8e6c070b07ac2cd7c7040027,
n 50 7 [28,0,39,38,37,77,35] 0x13644ce609d94b6189b2133ae96c88dc013644ce609d9001392ceb004d9135db726f5b43f1c1eb0b7e3b409a58cfaccc3ada1f8e17585bf1db564edcc76cd4e609d44ea099d898ec96135496133b04dac4dac13a89aa6877083b9b50409b22602e17905f585c985749f5c9858570b0264b13eb2e2f87585c9c079375c985c070b93342c20b364c10027,
n 50 7 [578,28,0,39,37,35] 0x2748045e09e6d904f3601178274b20136426bb000992130d8139204ec82676099d8139cc09c904ea09d409c360261dc1013a82013642602e001324265b02725f1cd80e1609d616f8e0804e0013642673009f5f981392f8e0a37e9aeb051ba99a13ebe8004d540749a375305bad268dfa0b,
n 50 7 [28,0,39,38,37,35,231] 0x11be5cc13e522694b04e4b134b482724e5e6dcd3672e9398009ce646f1600992264b011bfc707ac202373989f5a0bfdae6686ccd2330db526a43862c14876a2c136b136b04ea26a8f39db98ec79ea733b26a36a92761b04dad1609d62d5343b841dcda8211b85749f5c9808dce627d6878f004c9132d859211ba2dd726168b93342c20b364c10027,
n 50 8 [28,0,39,38,37,35] 0x9a5862736c89cdb0c4d2c84ce7d716cabebe2ce61364264beb579792e0ff57e792c26484d77d6d3af655fbed4df5d84d90986faccc957ff9986c264f5b5deb094fac2ef5b4a6275644cece62676c89d4e62676489d436275244cec3627529ac03dadd136b29badd13a9ab01f0ee08987735d6084c05fada43ecac0bd581e02e1364265beb6ab792df3f51af96c264f58594fae4ddeb9329f585bbd7266f58583d6166f5c982a9ff5837aa8bfeb84d5,
n 51 7 [0,1,60,5,3,115,4,2] 0x9c8e7648f24691b48da9e46b94d2f31439db046613309a215f054f2e797348da46d1e7e58ff44f7abe7c15d4c00ef0f1842f25dc16934e0b4982d2617260b93440c8f2031b481b2d26de060ae28e91c061358581867,
n 51 7 [103,13,0,1,5,3,4,2] 0x2721cfdcd5775297d0e76c11987a09985e4bb82d269c16885c41710323c80c6d203e8981a470308580e3923c91a46d236560afd364c2e4c2d97973cb9a46d23628070807085c42e20ee063fef4cbf963fd5edeb0ef,
n 51 8 [13,0,1,60,5,3,4,2] 0x25873794db0d2c94e7179459ccb91496c693192ca485765c7135d872086ccd2330d84933742505d331623b226731366239ce2392261b13262386c132fd7ba09803bdd12e00e0473ee38038970409b22623004c9132d85a4162c9f526285bb2600e16105803c982007cf81b2262313640c8c0648986c4c9031b0194cb304c0c5009971c00239e007cf8131189b200986c4c904caca659a20fca65628026062784a7c27fe094fa4c05fe16017fa4c253e0b05c7,
n 51 8 [1,60,5,3,44,4,2] 0x26909b2098e704d2098184c461364130304c0c13cb09920981804d9099cc0026484c9601301e7c0026c84d76001324261b00980c0026cb0158a38ad56aa0f68a3826d6133984d904dac26484c361324261b0980c0002d7c04dac4dac02d7c2b58e027460809b582013642623000992132d804c0600016be158585619c2b0ce1585815858205619c1000eff,
n 51 7 [30,29,60,5,3,4,2] 0x25873794db0d2c94e7179459ccb91496239f48473e4b004d9135db72686ccd2330db526ba1282eb456b644ce626cb59ccab92d6366b24ab86c136be9ac53eeeb59b460826d608131189b206460324051e36014792004c028f340c20334051e0a5f3c2bd4013644c4600057d067142dd0ce68584166867055ebe15e216d60ce030b014782c0619c028f,
n 51 8 [29,1,60,5,3,4,2] 0x4d2c3139b644e6d8626964267315b215d5709b21325815b192c0056c8ad761cff6b2130d873fccc9b3330d873fda480ac515ba1cff68a26d6c8ace62b644dace6056d61b136b244e8c362b140303c4dac515ba057460815b58213118ad90acbb84d902b2b779205616485616158670ac338561605616081586704001e7c0562315b2131184c90af961bb3cb24261b02600e7f9a15c0c1b303341cff0401d60b000079f]
def nb36 : Array Node := #[n 51 8 [29,0,1,60,5,3,4,2] 0x12c39bca6d86964a738bca2ce65c8a4b63498c96009b226bb6e4d0d99a4661b6a4d742505d68a26c899cc4d913398992261b13244c360980c0f04cadd84e6d18209c270409b22623004c9132d85a4162c9f526285bb2668584166c98201e7c09b2262313644c462648986c4c9130d804c2b0e7f9b6608261cff0400181e003cf8131189b200986c4c90026b8e6d983666dc704c83f66320f8133c129f0580bfe4c02ff0584a7d2602b,
n 51 8 [1,60,5,3,4,2,10] 0x13230d72f09b2c260304d21301826909b209cd8b3b2132b28004c0601364263ce001324264b00980c0026cb009b2135d8004c90986ca25ed2405628add2897b450980c0000c7c26c826760063e09805bcb39d92130d84c90986cb39d8a2b7404cedd0130ee09670ee68a25e084c06000063e013642682e001324265b0261585857262b142b0b02b0b040ae4c1000e8f,
n 51 8 [24,1,60,5,3,4,2] 0x1676184c46098e716711804c4613398004c90992c0026230981b8004c90986ca05ed2405628add2817b4504c0b7e028de59cec4613399673b24261b0992130d9673b1456e8099dba0261dc12ce1dcd140bc10099cc2623000992132d8130ac2c2b93158a15858158582057260806af8027905a4f04c0c13cb0992098180ac5013031404c0c1013cb0413a82d278130000d5f,
n 51 7 [0,1,60,5,3,4,124,2] 0x47923cade439c92e46bba2bab608e1cc1823304661e825cb9e5cda89e6ecf28f7b4b7c45d6c014fe97bc61e3085e48c2d26e0df0b11734e0be942d2b82c27b0323c80d96036580ca28fc6030aa1606028f,
n 51 7 [111,12,0,1,5,3,4,2] 0x3795072e46b8a6328730608cc3d04a17923058d9582fa50b4ae1610323c80d5019451f8c0610b01d48f246131171b2f4bd352796079607973cb9925e97bc61e30843859107c0ea0754f779bb3d60fe933f,
n 51 8 [12,0,1,60,5,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b29215d971cad761c821b3348cc36124cdd094174cc594ec959ccad994e730acc25e1b0ac029e1b94e295ba562ca7744bb8c05a7dc771897042c4656c9588c2f20b2d9d61585a416295ba56285ba02b2e380169e0ac4656c819180c9cb1b6592061b05629594c0cacb71818406e3cb040024de005a782b64ac4659f2132d9d68c4f2d89920add2b140056061780b8e094fb2c065e060197b2c253e03,
n 51 8 [0,60,5,3,4,43,2] 0x9b21311802669c26c82639c05604d78004d9099cc098ad262b0585651582c02634e132b08e00136426bb01582c0056930098d384da6667f68d380ac515ba667f68a09bd84ce61364137b0260001a9e131a704dec0353c136ce026f6e8099f77404e8c10137b0413030988c26c8260604c000353c130304c231e131a704c0c0562809818a02606080980a3c1000e6f,
n 51 8 [30,0,60,5,3,4,2] 0x4d2136413a0e09a4026c84ce6001324264b0009b2135d8004c90986c45fed2456e88bfc22f585d117fb4504dec267309b209bd84c9009af0992130d809bdba02746e809d182026f6082606131184d904c0c130304c051e132413030132b778a0260628098182026028f040022fc026c84c4604c005629179377ae4c515ba117f9a45c2c1eb0b3422ff0401660300008bf,
n 51 8 [30,0,1,60,5,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b004d9135db72686ccd2330db526ba1282eb4513644ce626c899cc4c90135e2648986c132b74132b762b9b46082715c1026c8988c1301582656295ba56295ba22ff37ac10ac45fe080135e06c8988c4d9032301939636cb240c360ac504c0cacb340c203372c100045f80135e04d9131180015ba56285771cdeb07acdb8e08005980c065f96019780c253ecb,
n 51 8 [0,60,5,3,4,2,11] 0xaf20269134809ad899a7004d21317704c7380ad262b0585651582c0262ee15c58004c90992c0560b0015a4c0262ee13037000992130d93abda480ac515ba4eaf68a04c0000dfc262ee09a1801bf826019f2ce86484c361324261b2ce8628add013437404c438259c439a27578202606017f800b38bb8261cbf098bb8b388c130304f2c2648260602b1404c0c5013030404f2c100107f,
n 51 8 [23,0,60,5,3,4,2] 0xb3b0c26c82741c59d9009b213398004c90992c0026c84d76001324261b2697b490158a2b749a5ed1426c80b57967436426732ce86484c361324261b2ce8628add013437404c438259c439a2697822cec84ce6136459ce6098182796132413030158a02606280981820279608076780565dc0026484cb604c2b0b0ae4c56285616056160815c98215c4026030000ecf,
n 51 8 [0,1,5,579,3,4,2] 0xb3b0c26c82639c59d9009b213398004c90992c026c84ce6136426730992134d84c909a6c098ad1604c568bb8ed5d8b8e135d85c7686c2e38070d85c76ba171f8dd171c2605a78004d90988c0026484cb604c2b0b0ae4c562856161309dfc0171dc60299e2e38b3b2131184d9167118260609e584c904c0c0562809818a09d40171c01c0563c5c70158f00014cf,
n 51 7 [0,1,5,3,4,2,587] 0xfb1b5d74957244d23655c3642f3794d90ba59e800de53ee29597a7ddd1e78bca2c79cb91496c693192ca48480af0241e0167090784090781f61b3348cc36124cdd094174cc50b03d7e4dbffe9300dfc2d39fe0b11a1e48623004c9132d85a4162c9f526285ba0241e0857260818207f96c79f658063e06b0cf01b276463b640c8c064e58db2c9030d82b141303140483c104f2c23b0581a180c167643,
n 51 8 [159,0,1,5,3,4,2] 0x2696189cdb22736c3134b2133995c5b257167309b2132595b19251f984c9b8e15d8b8e28c2e38436171ccc36171ccdd0b8e1745c70988cac43b25621c4613641464a8cb61324ac2c52b9374ae4c52b0b74171c15c72b0b171c4c0d9130ee23130eec898188c4c0c913cb0d89e59200a3154653158a0b8e0ae389818b8e0239e000169e136428d61fec84d761325461b5192130d8ac551baa31456e8130171c02d3c005c700011cf,
n 51 8 [159,0,1,60,5,3,4,2] 0x12c39bca6d86964a738bca2ce65c8a4b63498c965242bb2e389aec3904366691986c2499ba1282e998a26c899cc4d913398992261b13244c360995ba0995ba0132e3813644c4600992265b0b482c593ea4c50b745c7042b930400b4f03644c4626c819180c9cb1b6592061b05628260628b8e0827960800473c00b4f026bb13640130d89920982b74ac5015800b8e000b4f266fb2c065e060197b2c1f3e03,
n 51 8 [0,1,5,3,580,4,2] 0x2cec32af36c9579b618b3b2136426c309b2136184c90986c26484c3601bf29cc006fc2673000df9496001bf6325804c0e5f0009b2135d95b3dac8ab86cad9e66484c36013a333000984b80037e28037eab2b67b45009b213118004c90996c0260d6f800037eab0062f001bf02b0b040ae208b3b2131184d9167118ab9209e584c91570d827500006fc500b5f001bf013030404f2c100b5f000062f]
def nb37 : Array Node := #[n 51 7 [349,0,1,5,3,4,2] 0x36c39bca6d8636cf4e7179459cfb97496c63663258026c89aedb934366696330db52cd742c60bad31813644c4600986c03ee638f513185bb1342c20b362081b2262313640c8c064ba8daa4b030d80a0fba055d5340c20336a154160710182ea88133989b375ce603ee055c25cdbae1519a25c115c782c3e9f100bfc161fef44533e030ff7d4032f0187d3d5,
n 51 5 [103,84,1,5,7,2] 0x1dc8738b7cb6fa2dc6dc2f25dc160ce1619c1619c0f376036581b4062dc2c0619c02be3b00af8a7e8a38057c5b838be1619c2c33aa06015f,
n 51 6 [103,84,1,5,3,4,2] 0xde439fb9aaee8d9317fa2df3b616e3316fd0b7330bc977058de982c19c2c3382c3381e6ec06cb019ac0da0316e16030cf91d805bc538d8a71b14700e2dc038b70b0ce1619d5036b,
n 51 6 [103,0,1,5,53,7,2] 0xee401cf4bcdda593d8bc0f9bbc0fdc0e36e685e4bb82d10b882d105c40c8f2036581a580c98be879f01e070b030676373cb18a7e8be6634b00f81c1c5f0b885c55036b,
n 51 7 [103,0,1,5,3,4,53,2] 0x1779bbc8de541c9ee555e2dd458d9313fa679bb33346cccdbf4c1ccc2f25dd105a237a60b442e20b88191e40c4c06655f036580cd6cb01e58581833e5cf2e656bae15c538d8a71b140399807330b885c55036b,
n 51 7 [103,0,1,5,4,7,2] 0x74e7179459cfaca58045e26c84ceba5b2006fc013644d76dc9ae862c175a8b02696332627e07004d9131185b215c5d0ac2dd0264b0ac2d2d1342c20b362081b2262313640c4609e5ba01572584d964b0981e59a061019b9613582c0e20305b5a204ce626c80000264b0acab92d8cda3042b63050ffe0b63898c161e3f458c061e3f6b02ffc06c66b,
n 51 8 [103,0,1,5,3,4,2] 0x134b0c4e6d9139b6189a5900dff4e6001bf8b398006ffa4b000df9fc7c96002b6456bb134fb590986c4d3e664a237ccc36269f692000dfa2c01bf744d3ed4584c462b642b2ee13640adec902b0b24001bf742b8800df81585820571040562315b22606231303244f2c3627964898186c001bf7401bf136b001bf09a7cd2fd781822606684d3e080607800072f84d9159cc56c84ce6056571f0d82b0986c009815d18205625c1001bf00e5f00001bf0000c0f,
n 51 8 [0,1,5,3,4,594,2] 0x1364267309b213398097d2c30025f04c738012f826360a3de2ce730f57c5b2133987abcac857d00098838004be4804be4b0009b2135d804e8c2001309700097c90097c29cacbed241eaf74acbe11456e9597da2804d90988c02618c780004be4806a78012f83d5e2857262b141eaf740ac2c102b930459d90988c26c8b388c133b000097da600bbe004be026d62809818a026060809d41005df0000d4f,
n 51 5 [111,0,83,5,7,2] 0x74bb86b84bba0fa11870b2ee0dc16930b682e4c1cbf2ee03ed581f180c216060cfe643f3abed5f78c3c61442fcc0ea075,
n 51 6 [111,0,83,5,3,4,2] 0xd977507e9771aee8d9377fa12ef06091387a11870b2ee0dc167b05a4c2da0b93072fcbb80d501f6ac0f8c0610b030672ee43731a7abed5f78c3c61442dec0ea075,
n 51 6 [111,0,1,5,54,7,2] 0x3b90073d8f376c62f66c39bb0f4230e685e4bb82d2616c60b26efc982e4c0c8f203ed581d406a80c216060ce9675f29757dabef992d8f8c3c61442d2c0ea075,
n 51 7 [111,0,1,5,3,54,4,2] 0x1bcd075de6ef237363737dcd57746caeffd1439bb04c1c26f4261c2f25dc167b0b2b05a23fc2d2617260b930323c80d503a80d5ed581f180c216060cf973cb992260037917abed5f78c3c61442dec0ea075,
n 51 7 [111,0,1,5,3,7,2] 0x363af3794d8eb8db2c63ae0507c4c75c0004d9135db72686c336086da9b0141f6304aefe1698c09b226230b642b930d807dcc62b4998c0a0fc99a161059b26081b2262313640c4609d436098186c0507cc60981b1aa68184066d42a82c0dec060ba9ed2d9131d713652c75c0283e4b16700283e6304c8398d2cda304134b092c161a2f7b01fbc16967b40cf80d2ea4b01868bd5,
n 51 8 [111,0,1,5,3,4,2] 0x97c6d860025f9b618012f804d9099cc283e5640025f0d804be8adf630009b2135d890fdac8004be9b0097c36243f6a6c141f74487e115159e174487ed14026c84c4600130d804be56f6004be0a0f8a5726e95c98a0a0fba121f9a612f0b04ac2cd090fc104c0c262309b209818004be1b04ea004be026d62809818a026060809d4100faf00009af09b2133984d9099cc13486b2f80995c7dd01320ee809d18202625c10025f009af000025f0000faf,
n 51 8 [0,1,5,3,4,2,582] 0x26e605b9e098d8823d232e09a4411e3632e0fcecbf390b8057d000988383f3b2fce3ce3f38411e4b1bdfb1921325804e8c2001309707e765f9d76120f6b2104786c241e66484c36120f6921bdfba120f08a2b74241ed142607af803f3b2006fe001324265b0823c90defc50ae4c56286f7ee81585820572608275007e7118018f8fce10479209e584c90823c3602b1404c0c5013030404f2c10031f000037f,
n 51 7 [229,0,1,3,4,6] 0x1348cc04c6c661baf49a565040afa089e7ca68375e4b13cfb192132580158582057260804c90996c1baf24279f142b93158a13cfba026060809e5820dd79209e584c906ebc3602b1404c0c508b1f000889f0138304b3c19a017de0dd792130d84c906ebc3613cf8a2b7404e0dd1f9c2227c007e70008b1f]
def nb38 : Array Node := #[n 51 7 [229,0,1,5,3,4,6] 0x12c31b730db0d27329cfb86e9ccb86292d8d263259493f380dd786c05f78986c05f789e7dd017de56e80ac2ce615c99cc0992265b0b482c593ea4c50b7402fbcac2c2b017de09819cc13cb3981939636cb240c360ac504c0c500bef130304c0bef1d82c0d0c060b3b21802fbd7659f225ce77648986c4c9bb1b5d8a56e82776e805f789aecb3dd80befbb058374303705dd90c1b80eeced760306e3b,
n 51 8 [229,0,1,5,3,4,2] 0x7e739bf3b0c01f9d86fce731f9c1fcf258a63d8c90992c531e5241f9ce6fce5d9f44e782fbda7307f3c360bef3324261b05f7b490a63dd05f784515ba0bef68a0fce730ad0c0026484cb60fe79214c78a15c98ac50a63dd02b0b040ae4c107e739826763f383f9e48279613241fcf0d80ac5013031404c0c1013cb04051bc0005abc13c803f9e484c3613241fcf0d8531e28add01320ee809d18202625c11f9c05abc007e7000146f,
n 51 6 [0,60,5,3,4,182,2] 0x597706e17a65df0f4c69fa5dc35c593774c11c25dd0668582330f4230ef6437b442c86f66cf57dabef1878c20e5f977030b030670300a3c07dab03e301855,
n 51 6 [0,83,60,5,4,7,2] 0xe9770d7f32ee3ae34e12ee83e8461c3e6c0e5dc86e757dabef99377fcc861e308597706e0b4982fcc11da0b93441cbf2ee03ed580c028f03e3018550b03067,
n 51 7 [0,83,60,5,3,4,2] 0xd3b0e6cbba6d8669c5dfa738b2ee8b39f4bbba4b063de55bf25f469c2bb0abbe56bb097704366669c661b08d399ba18b05d3345801bc5dd0dcc862ee006f39a18d3a23fc3615a186c3133dd18f7aad0dd0ca3f04abbee34304158bb9581b8597705b4c8b8d3a2f7da61669c1618e000abbe0031ef0455e01588cac5dc0c8c0634e028f1b00a3c69c0c36063dee8c7bd5607d00a3dc606101b8c051e0958503e0686014782c0c253e030580a3c129f,
n 51 7 [0,1,60,5,54,4,7,2] 0x3b95574bc8eb92c79bb6317aadcf4b6379873761e8461c2011f84dcb9e5ceafb57d4b2bbfa5800bd8d46eb0f1842f25dc169305a59585b182cab7f260b93440c8f203ed580d960796036580c2a8581867,
n 51 6 [0,1,572,5,3,4,2] 0x6f2a0fdcd57746de61cdd82330f4230f779bbc9229c6c5abe9bc610bc977058de982d2617260b93882d0c0c76036580fb5607c6030d4063b03067,
n 51 7 [0,1,60,5,3,4,167,2] 0xbbcdde46f2a0e4f72aae5746de61cdd85a08cc3d08c3e5cf2e659d75d625e29c6c538dd5f6afbc61e3085e45dcac17d61637a60b4985c982e4d10323c818980ecc0d9603ed581f180c2a8581867,
n 51 8 [0,1,60,5,3,54,4,2] 0x25873794db0c02b64ad77f9d9012f86ceb1aa786c04be4f4e721f290e73ee5d25801bf2a9792fa482e385765c72b5d872086d83a4c1c3612400037e0b8fb5d92b3995b3b5ce6002f25159e1b0ac005e1b0ac00de56a30981d6e806fd5641dd171c1b8ee312e08588cad9159770bc82cb67585616485616561615bad17de1618f27d4986385ba2e38215c98200c6f82b1195b2064603272c6d9648186f2c2607660309e5d9e5800dfba01bf5581f596e303080dc79608009bbc018df,
n 51 6 [1,60,5,3,184,4,2] 0x1bc87381e6ec06cb03abcb9aac6de628e1ced823309a079756099b58edac538d8a71b540c76d658fc610b70bc977058de98581858051e160ce1619c1619d1,
n 51 6 [84,1,60,5,3,7,2] 0xde439c02bf93ae015f1470e5b63611b7c0e08057f23b3ae29c6c538d8057c98be015f1d842dc2f25dc160ce0b0670b0ce0b0ce881e6ec06cb018057de6d018550b01867,
n 51 7 [84,1,60,5,3,4,2] 0x1b61cde536c31b64a39ce2f28b39947640c57c6cc651bf00af9470d8576153bc4d761c821b339b1986c29b3374251c174cc51eebb276e63b66eb9cc370bc36315f0a73b1b1d8a39957dd04cedd0cbff04a9de00e760813644d05c2d90315f0d8c57da616360b1470cfd0671470b743380385841600e19c1130887c013644d7607901853e58db2c29c0c6c06ab0ae28e88cf55818a3854ef0018afa377ecea0676094f82c0c3380c16129f067,
n 51 7 [0,1,60,5,3,53,7,2] 0x1bca83a5e6ed2c91b57f7b1e5cd8c54b637999e6eccc6ccc6dcd607008ff2e797314e3629c6d2d4766c64c4f63eae01ccc039985e4bb82d2617260b930b4985c982e4d10323c80d9606960328df81b189b2c0796a8581867,
n 51 8 [0,1,60,5,3,4,53,2] 0x4d9135dfe7646d8731f298ec31b64171ca738bca2ce656459806fdd1aa7f4a00df8012f8d98ca7dec650d99aecb8e26bb33640004be0b8e66eb072983ba662e67644ce626ce673982775c4e8c1302cc36025f0a732e1beae2a237dd04fabba2e38cee380389719813644c46179498ac2fac162b02cc36025f69858d82c593ea4c50b764c01c2ccc1600f26330081bc0d9131189b2062304c0c4c0c13599babc0c29f2c6d9614e0636032996609818a2e38cc13cb19800753c0206f,
n 51 7 [0,1,209,3,4,2,6] 0x3dde9198d84363348202afe83099274a0ca0f4cdd04a330157f418ac9b960c525b1a4c64b29201674183dde12e83004c9130a740e482b14ad5671c504a70ae2080abfa0c2afedb0b830596ded27b2d85a4162c7a88a16ec408af0b1db782c024f88111e088e09d410157f6d855fd0607b60326a36a9206360329b594d653032aa0447818e43c060157d4115ea82c0e20305d51,
n 51 8 [0,1,60,3,4,2,6] 0xb8e0269198098d8cc369e9341f9d060992702b282057d044c3e5341f9d06159371f9c1b4f258987d8c90992c004fec101356bf823f382689cf7e7418fce0da792130d84c906d3c36130f8a2b7404ce3ba056160815c9820fce837e76d8004c90996c1b4f24261f142b93158a130fba0049e0026060809e5820fcedb7e7418fce0da79209e584c906d3c3602b1404c0c500002af00024f]
def nb39 : Array Node := #[n 51 7 [0,1,209,5,3,4,2] 0x258737769b61a576539c5dda2ce65bb1496c693192ca4857607bbc10a785cc10d99a4661b09266e84a0ba662ab47d76ad4f39b683d76009922614e65c9056295aac838a07bbc0002afebb0abf81b85dd82cb6f693d96c2d20b163d4450b7407bbc10ae214408af0b30cf82c02ff88111e02afe06e157f5d81837019351b549031b0194daca6b29818a03dde082750aa044781977bc060197d4115ea82c0e20305d51,
n 51 7 [0,1,209,5,3,4,2,6] 0xe690d9376a0e5745bbaae2a5e60dd83dde3691b4f4bd281b1f7612eaeff14e914e9ab2d5955e1e1eec64f882d1bb06e0b49a705a217105a20b8d406a837bb01aa0329475406a80d503067,
n 51 8 [0,1,60,5,3,4,2,6] 0x2e3a44d236025f0d898da4025f1f9d7613a0e95d94acbd00dfba57d28037e3f3aec5755cb76292d8d2632594900fce0b8e1b4f0d971c4c365c7130fba5c72b74b8e09fd89d1826aedf1357778f75d84cbb3ff9d767e740e48986c4c940e1b38e295ba099c7745c713a304cb8e158595858572657263f3aeff381b802648996c2d20b164fa93142dd171cac2c2b2e38024f0098189818279627963f381bfe75d8183701939636cb240c360ac504c0c5171c4c0c132e38000abc0024f,
n 51 8 [33,0,1,60,3,4,2] 0x7e765f9d8600fcecbf39cc7e70a0bc962bcf6324264b15e794907e739bf3b23f38505e484c361324282f0d8579e28add0130007ba0fcecbf388c0026484cb614179215e78a15c98ac50af3dd0273f007e711bf3b23f38505e4827961324282f0d80ac50130314000bfbc009cfee38093ee3c185c7686c2e39986c2e3b5d0b8e1742e386e3842e3b6e3b42e38416171da0b0b8e10185c7680c5c7,
n 51 7 [349,0,1,5,3,4,7,2] 0x73cb9e52f23ae1b63cb9b1ba96c7e6dcc19a09a33341685e4bb82d105a5be705a216d05c40c8f2035406a80cd606d030b70b03067cb9e5cc0f578ae9f685a10b885c40ea075,
n 51 7 [121,0,1,60,5,3,4,2] 0xde541fb9aaee8dbcdb94186ebe36d059bfadcb9e5cc538d8a71babed5f5aa3ace1792ee0b1bd305a4c2da0b93440c8f2036580fb5606d01e5aa160619dcf2e79252c6c563e8281ef167fb930b930bcb03cb03,
n 51 8 [0,1,60,5,3,4,7,2] 0x4d91339fe7652d860097c2675d2d90006fd8ce6006fc4ce6c6c800097c00df8026c89aedb934de3ed0dc7046a9e16ae38012fa58cca7de66d25800dfb182552f0b4c6b5d9133989b2b5ce609b877c4cae3e09fd89a8c9613456f8097c960097c006fc4cfe3e01bf31801bface6d18209d670409b226230b642b932b930ac2cac2c0097c961585a582cc62b4998c00dfc99a161059b260800fde06c8988c4d9031182796279609818980c96136592c012f800df98c130363659a061019b9608002ffc007ef,
n 51 9 [0,1,60,5,3,4,2] 0x1f9d86025f9b644e6d86fcecbf39cc037f16c95c59cdf9d90097c9601bf6324dfbec64b00df9497e75ddc74517b26fcf37dfaeee3b590097c3771ccc937d79986ee3b49006fddb8e114b01e176e3b457e7644d5cde73132767b2fce730097c91351c786c4c9c1e4804be1b006fc52b5717ba26466f1401bf7571cd5847ab8fc1132ab79ab8e084c46566e9f64acfffe2309b2132da017d007e4959637cb61324ac2c52b9374ae4c52b0b7571cd461f858256166ae3820005fe2606c899bcfc462682bf644c0c462606489e586c4f2c913030d898194d041e8d8f144cb4de53158ab8e6988fc0c113033571c1000032f0002ff,
n 51 8 [1,5,70,3,44,4,2] 0x877d862b0f9b64131ce10efb210efb2131184d90877c46158792130d84c90ac3c3610ef9cc707099cc383a992c7070992c02684e010efb2131184d90877c4615879209b584c90ac3d3638386ee000e0e26d61bb8e0edddabb0ddc26bb06eed0d86ee130d804c060ddda0306eed2c706ee2dcb1c377001ff0009b213118004c90996c02603000983b8383963b8394c7070995c400266b03770b737734377,
n 51 6 [1,5,70,3,118,4,2] 0x9c87381e48c069d3032e46b8a979a98a0602dfe6a9566c0c59d52ac72b73066a46dc038f0334a2ae7821792ee0b48d3a2060b58e50b07b782ead058b7,
n 51 7 [29,1,5,70,3,4,2,11] 0xca4b6491873f4575162a411dac566b2302ed6935cd811bfd28b7342dc8c1b9a936e69455cf041646865dd6d2b692f4a430876b68b768b7452f80d051e064605c063690329aad018b70ee0343,
n 51 8 [29,1,5,70,3,4,2] 0x183f618bffe6d9139b618307ec8307e730e0f16730e0e525870763258e0e0c1fb22cc28dac4617ff9226d69b136b242fff4d83838ae0ee8e0f09dabb109c518427686c42728cdb84276ba109c5bba2138022f80307e23eb4364991e8623060fd905192a32d85ffe48383bae0e2828cae200a335821385ba139a2138307ec85987764183f11828c36a3242fff0d813051824fe0084e16e84e6884f661dc16166060b0e1bf,
n 51 8 [1,5,70,3,4,17,2] 0x104fb2131184d90827c46104fb0c78709b0c209f64131b00827ce6415f8b642673009d194002603078725e1c96415f292104fb2131184d90827c463c38cae003c38275195c7870136b1404ea2e576aec65709aec6570000026725e1ccdc32bb5d0cafc6e8cae1338004d90988c02603000983b83c392f0e5b0051baa314415f7426cb0009aa0caee365734657,
n 51 8 [8,1,5,70,3,4,2] 0xc5fb0c3c3cdb0c18bf6418bf3994e7e2d9099cc18bf641e1c365184729cf94360c5fb2131184d9062fc460f0e9b7870d8f0e026d62809d459ced5d89ce135d84e7686c4e77870d84e76ba139f8dd139c2670009b213118317ec83c386de1da600a3754628a73ee84d96001354139dc69ce689ce0c5fb2131184d9062fc4609a401462809818a0000013380981a20261dd1,
n 51 8 [690,0,1,5,3,4,2] 0x291ec3141fcdb22736c30523d90523ce61e8f8b642b1ae0a47b2141f92c0ad8c961e8f2920c2f6aec030bc56bb00617b43600c2f00e1b00617b5d00617f1ba0185e0a4788c56c856860a47b2056f64815c4907a3c50ae215c41e8f7400c2f718185e6806178291ec89877118987764148f118507e489e586c4f2c90a0fc3602b14565307a3c50030bc01c0c2f34030bc281bc0009dfc148f64562315b20a4788c283f2415acc90a0fcb60f47ba2b1456e83d1e28061780013bf81300c3ff0000c2f,
n 51 6 [0,5,70,15,4,11,16] 0x5898ba4a11c92dc5d1770586bada56d2a65532c9c64e299b4cd86f7fdb86f7fdbb5c6de3362d48db86f7cdf6e081954c0e4c071031b48199b3c07edd56818b7]
def nb40 : Array Node := #[n 51 7 [0,5,70,3,15,4,2,11] 0xca4b649187382e2404f23431775b4ada6253172918eebc54823bb2719388172302e4699b4cd8874310e86a65532f19b169183735236e21cd436b8da0c980e2064605c0636907701a181954c0d56818b7,
n 51 7 [174,0,1,5,3,15,4,2] 0x124639c47864786b695b4948dcc54823bad23fb35236f4668007dae36c5cc8d14adc41658b176f1b62063b018da476031d954c0da0616f26038b299b4cd898aecd4caa6505a57bf938c9c55033b,
n 51 7 [0,1,5,70,15,4,2,16] 0xca4a11c9731d774a34cf738b0d75b4ada54caa653cee679dcd33699b90f1721e2dae335ce8cd48dbc87362c12c4c5c160f1dd7a295b885a293478db1032a980c1dc063690770187755a062de4c071,
n 51 7 [0,1,5,70,3,4,2,143] 0x3292d92461cfd148c6b8a90471315d98172302e4699b4cda9954cb4668976918373526dcd71b410b44868a56e25898bc5268f1b6226030e6f8191817018da4065530355a062de4c071,
n 51 8 [0,1,5,70,3,15,4,2] 0x961cde536c34b3adc46758d13c47add91464d196fc3925399c1c9cbe732e4525b1a4c64b0ebe941e2f50ec9c03c4651a8711fa7268d37464fa74d94657462b0981d62f072990715abb33b946dc9a1b33ba8cdbb4928da25cdceed33bb431f8cae30c768a0038fc446759353c471ca25b7b49ecb71240383bae270788ae4c35de9315c41aef19ddc79dcd8b8c0d90ee460eec8188c5186e8c9031b07709818737c06130ee0e6f8e0e2f0729818a0000e3e6770ee9303880d261dd1,
n 51 7 [0,1,5,70,3,4,2,98] 0x6525b248c39fa8b7516ea5e651ff1582b91817234cda66fb17d8be335c6460dcd49b735c6d042c86890d14adc78ba3d8a4d1e36c4a21e03683f8191817018da407d2c755a062de4c071,
n 51 7 [9,0,5,70,3,4,2,11] 0x6525b248c39dc5e2e91fb7752f3938c9c40b91817234cda66fb17d8be3362d2306e6a4db9ae3683260388191817018da407d2c755a062dc1646862eeb695b4948610e43e36f1818770343,
n 51 7 [174,9,0,1,5,3,4,2] 0x248c39fa8b752f3691fd9a936e6b8db17323452b71e2f1eb78db1031d80c6d203e963b40c2de4c071237323735b4ada456f1b78c1606760676ca66d337d8bec582d19dfc9c64e2a819d9653c562e3f,
n 51 8 [9,0,1,5,70,3,4,2] 0x25873794db0d2cf4e7179459cfb9749670751f9f4964ec9b4bc4651b2711db7268d37464db74d8e0e8be0ee90745b57653728db93436537519b76a4d778e2dc6eb5160020fc446759373c471ca25b7b49ecb7124e0eeb89c1e22b9303a7a4c57101d3c53771d37362e303643b9183bb206231461ba3240c36383bbc1d5606e800020f94dc3ba4c0e20349877475b88ceb36ef88f5bb228c9a32d87594518ac0a301d3c53771d37344bb8c38383c5e030ac78770563c061e2f077,
n 51 7 [267,0,1,5,3,43,2] 0x5d70e79bca6c39eebb2539c5e516732e5da3e966c5a32f536d5d8164f135db72e30b27f1b66cd0b27b78d36d778cae375a2813644c39df3b27870598f15f3f4f9c52cc7ba02c9ee30b279af9dc606c8771ce0eec81873826069b04c3ba6c0ca6d653594c0caa9a06660336a33127be067ce09d4f9d6d9130e713656c39c1cde36a7adcd96d75c7a7e9b5b29d18a09ad94b66e999b4cd5b19826b67ce098f4fcf9f4c06b752d80f4d5,
n 51 8 [0,1,5,70,3,4,43,2] 0x13644c47add95b619e1c2639d6d907594e7179459ccb9768fa5e0e2d197ae0e3c396d4611ca5b5cec8988c4d95ce2304cfb89958262ccb61341a7f872d9e1e3b94e8c504e3b8ad5d8d5c4d76dcb8dabf1b44b9ad5dbc612ed698d5fc3b4dab66bbc6571bad144ce009b226237b6401e1fadecf0e5bff15efa7b14b7feebd8ac013039bc35771b5735edc606c87723077640c460981839be098770737c78769f872d81462826062800099c6adf819ec130ee7b,
n 51 8 [30,0,1,5,70,3,4,2] 0x12c39bca6d86964a738bca2ce65c8a4b63498c965253bb2262313653b88c7874df8724cba6e1b94e8c504e1b8ad5d915c4d76dc9a1b22bf870db526bbc6571bad144ce009b226237b64787eb7b3c3970bc57be9ec52e17baf656f60098117e22bb8e2b9af6e303643b9183bb206231e1c37e1c9028c504c0c50001338d59f033d8261dcf604d91311eb765abf5ad8146ed18bc1dd2cc013022fc45771c57344bb8c3c383c5e030ac78770563c061e2f077,
n 51 7 [227,1,5,70,3,4,2,11] 0x73496c9230e758e2963a2c54bcea5d1f21d7aa4605ea9566d4caa6516e685b918373526dcd0b7682891a19775b4ada4ab1ca43087ab45bb45b9443c064605c0695b01954c0d96d018b70ee0343,
n 51 6 [208,93,0,1,5,4,2] 0x491873b48c1b9a9607890d148061ed0b62064605c063690368185bc981833b2462a56c50b4a162c40dac0cbd2302fd79a7ad0b43d883e3e58e06e9400de5,
n 51 7 [208,0,1,5,3,4,2,11] 0x3292d92461ce79cf178395162a411c2682460dcd49b7341682c8d0cbbada56d258b290c2d0b580cd64605c06369019ac0da033580dad1b8ac15c8c0b91a52d29653685a110e8621d0d5036b,
n 51 7 [0,1,5,70,3,4,11,16] 0x32462d2f492c92da45738b0d74b4a5a40b91817233cee679dcd33699b90f1721e2dae36f19ae349b735c6d048d0c5dc16b695b4bdb8eebc8610e43e36f18191817033ce0373031b480e2c4c0d56818b70ee0343]
def nb41 : Array Node := #[n 51 7 [93,0,1,5,70,3,4,2] 0x9230e7e91b9ba9798172302e4699b4cdf4f39fd78ed2306e6a4db9ae3683121a295b8f1747b149a3c6d88191817018da407d2c755a062de4c071648dcd6d2b6914ac2615dbc6de305a1c40c26828f,
n 51 8 [0,1,5,70,3,4,2,11] 0xeb489a56fc396c4d6d3e1c92179b234d90ba447d2d5ff4bc1c51a2797ae0e35b91a2ca03f165231496c693192c02656265609857598d6e23d6e02e3dc4725c9134d899325d36f1ca6894f141378e2f1cd7e36897366bb78c25da06e4d7d6e06ed2334364d7130db526bbc6571bad1401b78006b7eb43004c9132da1a48629373dd26a78a87d218ac013083f90cd10fc610e6a1b8c13030737c132eaf839be0602e1dc8c1dc05c0c8c0648986c4c9031b0194c991e282606280001b7935c70c78190c130ee43,
n 51 8 [23,0,1,5,70,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b29235b9cf5bb23dce78dc9134d89938dd363ac504f4b8ad5d8004fd6ebb6e4d0d8004f130db526bbc6571bad14029781adfad0c013244cb6869218bd6ef58a87d218ac013076790cd10fc610e6a1b8c0d90eee60eec81b980c9130d8992061b1d6282606280002978004f19cbe064304c3b90e6bf591802648996fc393c1c5eb77ac5e0ee898ac01303b3c0013dc6004f344bb8c35b83c5e030ac78770563c061e2f077,
n 51 8 [0,1,70,3,4,53,2] 0x136426bb061bd9061bd861e1e63b0c186f640970061bce62e8f8b642673028ca2e8fe9a51f45d1e5341e1c6dca3631747946dc186f64262309b20c3788c000026704ccde1c6dc78701360e2809998a013642623061bd9519a00a37183c38dbbc3b4c0146ea8c50ba3dd098038004c660c37b2131184d9061bc46000004ce1b7871b700518a026062812e019c7e18cde0261dd1,
n 51 7 [174,0,1,3,4,6] 0x9a58602636c319e7a4d3eca2b9fe9a7df4573e53433cf258ae7d8c90992c573e525f66803edc601324265b007dbafb142b9f7409803ec4619e792130d84c9007d8a026062866ff867078099da200003e035b8679e482649c264803ec5013831404f6d101383446b7000001f,
n 51 8 [0,1,70,3,4,2,6] 0x25c04d22690131b1336e2f0f49a0d6e8304e83814651467f4d28fa28cf29a0d6e836b7a3aae35b85e1e4b1467b19213258a33ca48d6e1c3800d6e099123dadd0635b85e1e484d3613242f0f4d8519e53518a02671c5519a00a371835ba0dadc0dc0026484cb600a3754628519ee84cae2001300abc098028c99c1adc0ddadd0635b85e1e484c36132401462809818a04b8066ef866f780980e3d1,
n 51 8 [0,1,5,3,774,4,2] 0x1caf618c43e6d92af36c3072bd9072bd90988c26c8395e230c43c909a6c2648621e9b072bce61c1e439cc383a992c7070992c02684e0dddabb0ddc26bb06eed0d837760e1b009b773306eed741bb85d0ddc026c84c46001324265b00995a18004c032f070775c1ca638381bb826ee686ee0e57b2131184d9072bc46188792130d84c90c43c3609d401c1dd0ddc707037704ddcd0ddc2bd3c336fc04dad1,
n 51 8 [208,0,1,5,3,4,2] 0x1b3f618933e6d9139b618367ec8367e730e0f16730e0e525870763258e0f09dabb109c518427686c213b070d84276c27684270c270884e0d9f88fad0d944a7a188c1b3f641464a8cb61267920e0e8b7071470704270509cd109c1b3f644c3b88c4c3bb20d9f88c24cf244dac3626d648499e1b070715c1c4dac70704270509cd109c3367c372bc4c0c161b6fe0d9fb22cc28c7b88c24cf25464b5192126792c09802138284e6884e14656885181d3d11c1c00427,
n 51 8 [0,1,5,3,4,681,2] 0x218f64262309b210c788c218f61878798ec30863d904e6c0218f399067e2d9099cc0a328004c41c1e1c9787259067ca4e576aec65709aec65700099c32b9986c32bb5d0cafc6e8cae01364262300995c40026019783c392f0e5b0051baa314419f74195dc6cae68cae10c7b2131184d90863c460004ce1b195c7870136b1404c0c5065719b2b9a32b86eb786687809d51,
n 51 8 [267,0,1,5,3,4,2] 0xbfec30f0f36c3017fd9017fce63b8f8b642673017fd907874d94611c771e54dce76aec4e709aec273b673b427399ce73309ced74273f1ba273804d90988c05ff641e1d36f0e834f7ce00a3754628771ee8273b8d39cd139c05ff64262309b202ff88c1e1d3609d47870136b1404c0c504e719a739a273836a786657809d51017fd90988c26c80bfe2304d201dc794d46280990714139c669ce689ce026568809822fd11e1c004e7,
n 51 7 [344,0,1,5,3,2] 0x17fd9017fc79c0005ff6405ff5d80433dae80433f8dd7d8a002ffb202ff80baebb20a375462828cd0051b8c005ff037010cf5d70370136b1404c0c500e1c04ea33013034404ea8800bfec3017fd95d761809a58a026914010cf19809a466026b68809a5103bff09aa130184d5,
n 51 8 [0,1,5,3,4,2,386] 0x99186667826ccbf1dffa465c13484c65c1add904e83814650009883835bb2d6e3ce35b877fe4b2d9fb1921325804e5b8425bb57625bb5baec25bb43625b84c3612ddae84b7e3744b70995c400260197835bb2d6e02e001324265b0051baa3145b3f7412ddc696e6896e09d401adc0dc4b71adc3bff24261b099200a31404c0c500e1d2dcd12dc0d6bc37d7c04ced1,
n 51 8 [174,0,1,5,3,4,2] 0x1adc46d6ec3006b711b5b9cc6b70a73c96295f6324264b14af949000fb4003ed0001f6b7000f9123c0003ed0d8000f84c360001f6ba0001fe3740007c1adce6d6e23000992132d8539e4852be29b4be2e9c03e22852bee80003ee30007cd0001f06b7118267635b8539e484c36132429cf0d852be531660260628003ef8003e68000f854cf84b578099da209e4029cf24269b099214e7a6c295f298b301320e28000f803ef8003e68000f80995a20260ecf446b7000001f,
n 51 7 [95,0,1,5,70,3,4,2] 0x9230e72918d715208e05c8c0b91a66d336a65532b48c1b9a936e6b8da0812fe460b48d3b8b942cac1646cf682f8c0c8c0b80c6d2032a981aad0316e16030eecb991a5a52d2ec596cc267df8dbc6d443b8187703,
n 51 8 [0,1,5,70,3,4,2,16] 0x707489a52fc392c4d2d3e1c93979b734d9cb800d6e0e0f164b3838992c02600df598267dc4cac6b739eb71e71ee73002f92269b132400be9b1c1d17c1d21c83a2dbbddbc625dc7bdf8da25cddeed37b946d7334366f7130db526a43f1c5b8d21da8b0012fc2cb47e171eb44689f10beb0b1addcc86501f430b730596ded27b2d8592383c5a24e5f885a2e22b004c587e89a17c60b362e304c3b8987704c0c4c063ce1ddcc1dc79c0dcc0648986c4c9030d8e0e8b04c0d16000097e6f70ee0b03880c161dd1,
n 51 9 [0,1,5,70,3,4,2] 0xd6ec3f0f36c89cdb0dadd96b739f078b64c99f16736b765e1c97c1d8c9a36325f07292d6ec89b35bc462646af65adc46f0e489b357d3626469f25e1d36e0e53a3669f8a26465f29b838a25dabb012e593f5d8097686c04b965bc36025dae8097e374097099c1adc46597f4364b7be86236b765e1cb65c0f7b24b87ef65b78725c1c52e27c5d2e47c457077566cd1f880ac784caade16b300cbc025dc612e6812ed6ec89877118987765adc46f0e4899737c3626659f25e1c36e0e53b32ddf8a268b3f29b838a000133812e02b1e039be26060b01e2f]
def nb42 : Array Node := #[n 51 7 [0,1,5,3,115,4,2,10] 0x8c6c90da6d28cef19d791afdc4ff9bbcdda46d23615ca77dd4f235ca69798a171839bb046613309a215f054e20b4725dc16934e0b4416885c417101e43b805bd23691b1d98d3c3b82ba9877e30f1842e2171,
n 51 7 [9,0,1,5,115,4,2] 0x3cd873635d36c3f30d7e86bc591a2c35fa230041f0d8107de7d0d8576053bc2baec235c10d99f98cc3617999ba18b05d3345c44615c35c2b88e235d12dbdf99ecb7179803bcaf1f8f511633c0ae029de0853bc01e208186b877230770d7032301bcf138db13bcc0c6c06abc4fd6275581bb89dc606101b8f138589d2607101a4f13a2a6230ae1ae15c46a61ae0083ef3020f96d4de649cf0397d4fa531633d33ba029de0853bc01d4c10bee24e780d4f1394c06057,
n 51 6 [0,1,5,115,4,11,16] 0xa61aeaf7f4a9f9925b48aa64635e2d55d23691b10af82a61007046613309aa6862ee0b5b4ada5edc8d1e4308070819ac0dac06d606369019ac0d2380cd6036b,
n 51 7 [0,1,5,3,115,4,2,11] 0x3292d924639c15dc63e2d6f94e05c8c0b91a46d23615ca77dd4c8c8e3e534bcc508038247b608cc26613442be0a982c8d0cbbada56c862e0f233f90c2ba990c201c2d6033591817018da4066b019ac0d2380cd6036b,
n 51 7 [0,1,5,115,4,2,16] 0x2fba4097e94b5325812ffcd2a649cbcd8d74d9cba435c7b94e2c99c00128f0077a2c35c09478025f86c097e4c586ccd227e215f0a98206ef09994c206ef0806ef28c235c10d99a4661b0926690e18b0521ccd161653885744a61615c2c04a3c6b90c8e3e861635c165b7b49ecb6169059237f18b4450ff0b45c401c2c20b007882015cd6530322e030d70eee60ee1ae06e60325ac6cd64818d80cd89f6b8b359b83e068b6b71818406e36b09ac160710182dad1,
n 51 8 [0,1,5,3,115,4,2] 0x251ec304cf36c304a3d904a3d90a376ec8251e2302670d9339243e786c128f3985f744af9cc2fba992c5f726725804ce0ddc2bb0ddc518377086c1bb9986c1bb99b773306ee16eed06ee66ddc42be0ddc2ddc21bb8251e23eb4364bb1e862304a3d902672499cb600a3011bd460317801de0d3782fb96b7e2bee5317dc0ddc13770070ddc128f66cc3b88d10be1dd904a3c4604ce1b2672487cf0d8bee1bb8002fbd9b586ee2fb81bb826eee30ddc26fbc345fd107e060b049cf,
n 51 7 [1,5,3,44,4,2,145] 0x3fe366b4e4724d636c8e0541f94d807fe6d2c819acec92af00058784c76c82a0f001ff0d807fc9030dac735a9907299ad6388381507b22a0f005bd4f253258130f00ff92c098131e000009b207d86ccd2330d849330184ec101999d8ccb1c2a609639994c2c911f936b498575e16d60b01743c90c05c2f20b2dbda4f65b0b490c0616760b01a18ec2ca7158e894c2cb1e200e16105803c41,
n 51 7 [29,1,5,3,4,2,145] 0x22f8d9ad361c9358dac380b1fe536045f9b4b2535c5907459aca41c5005be2f28b005bcb91496c693192ca484131e10131e0098263c20263c0fb0d99a4661b09266e84a0ba662859257f26d6930fbfc2dac1602e8792180b85e4165b7b49ecb6169058b1ea2285bb10070b082c01e208181dde00131e0364ec02de3b640c016f0045f0d8117c9030d826004c780022f8ec160710182ced1,
n 51 7 [0,1,5,3,15,4,2,145] 0x8c6c90da6d22cff0267d11f205f2b695b494a62e4f38a904774257bf6839fb0466133046651878a4d1c817452b7105962c5e2100f1031d80c76031b48ec063b2a981a4701864c071,
n 51 7 [9,0,1,5,3,4,2,145] 0x4636486d369ea2ddc8d7752f308cefda0e7ec11987a099c5268e40ba295b8f178f62100f1031d80c76031b480fa58e91c0619301c62398ffcac71fe05f205f2b695b48a01c201c20b033b033b,
n 51 7 [0,1,3,4,145,6] 0x4b700070e91983871b1983871b70e360e1d2e1d207d94465fd199f661c465e519a23fd943ed4c03ff11979506473f92c465ec649c392c465e525f600e00fb0511db604cfa0c099f6da23a0c0e1c93872d803edd7d8a1197ba22380070e2f380096e070e1b3872401f62beca611978a11ebe11f1e26060b08fbf,
n 51 7 [584,0,1,5,3,4,2] 0x49cbcde53672e01393d927279ccb91496c693192ca48413fe1013fe07d86ccd2330d84933742505d33142c05d0f2430170bc82cb6f693d96c2d20b163d4450b76200e16105803c410364edcc76c81b980c96b1b359206360355b594d6ab0315adc606101b8dac26b0581c4060b6b44925ec800125fc36497f24cb86c76e0027fc104ff801bda5b4f0519be43167f82cccbe431c7f82c149e3b1bef80d387e3b84e03,
n 51 8 [0,1,5,3,4,2,145] 0x1338da671b04ce94ce91c9f8d8cb82f3b2bce99e6c5e74474c7794261ea620e04cf9db84c3ca20e0bcecaf38f38bce1c9f92c261ec6493392c261e5265b865b844b70009cb70896ebcf2dc843e12dc21b096e661b096e66e84b70ba25ba2381ebe04cf80afe04cf806fe88e0c7782f3b2bce02e2f38133924ce5b0e4fc904c3c532e7c5d2f77c4504c3dd04b7052dc01c4b7179c4b70005e7b33b12dc5e702670d933921c9f86c130f29917327f8a268bff298261e280004ce151be1391e26060b09dff,
n 51 6 [13,1,5,44,4,11,16] 0x5358ea6b1d2a7e6496d22a9818d7030423c0c6d206b1c1530803823309238199a9ac75358e0b5b4ada5edc0c86100e15358e28e15df8d76b48da46d569ac45ef6b,
n 51 7 [13,1,5,3,44,4,2,11] 0x19496c9230e713018033c0c8c0b80c6d206b1ca658e463abf29a5e628401c123db04661247031982a60b23432eeb695b4818770321ac75358e01c201c2d615d79ac8c0bb5a46d236aa9ac714769ac2baf6b,
n 51 7 [13,1,5,44,4,2,16] 0x17dd2d1df4a5a992c625fe695324e5e6c6ba6ce5d21ae06530ee26500058784c1dc35c05878189786c625e48186cccb1c2a609639994c206ef0806ef28c235c10d99a4661b09266030c5820333458594e2b1d12985963805878d7218eafd0c2c6b82cb6f693d96c2d24301858770580d0c1de200e16105803c412ae536b58e6b298312f00b0f398a83c35dace617bf25ac6cd6485efc360f2f274bc01bbc625ed6b09ad26418f0b1063d26d60b]
def nb43 : Array Node := #[n 51 8 [13,1,5,3,44,4,2] 0x2c3d86001ff9b618161ec8161ec898771189877640b0f118003fe1b007fc90aa3c3605879cc2fb9027ce617dd4c962fb803fe4b17dc5983770aec3771460ddc21b06ee661b06ee660306ee1018377332c706ee12c70ddc0b0f11f5a1b2403f43118161ec8003fe4803fe5b0aa3c90033c060bdbe1301f5a183b82fb963afb94c5f7037704ddc01c37702c3d9000ffa2ffd902c3c4615479200ff86c01ff242a8f0d807fc1e5e054f802fb96386ee2fb9bb807fda001ff6b498007fc1dfe930591f,
n 51 8 [13,0,1,5,3,44,4,2] 0x961cde536c34b379d9131189b379c46003fe1b00ff920dbf0da99ccbee267353c94c965f700ff92c09a13a9827fe15d8ddc4d761c821b3348cc36124cdbb99844b82ddc26625c66ab0a982ab33298588d0f2431185e4165b7b49ecb6164800cf004c11cf0b29c6ad12985aae200e16105803c410587b226231364161e23001ff0d807fc9154786c02fb82cc0003fe17b7c66a78261647da3b2007fc4d968e23c8e4807fc3601ff272386c1e5e054f817dd5637720eab6ee01ff682f3c205e7a4c1dfe16077fa4c179e0b0377,
n 51 6 [13,1,5,3,118,4,2] 0x2721ce0792301a74c0cb91ae2a5e6a6281873b608cc100e48eb1ca30e1792ee0b48d3a2060b58e50b1edf82c202dfe6a9559bd40d96046fb13b552370b,
n 51 7 [29,13,1,5,3,4,2,11] 0x3292d92461cfd15d458a904708038247b608cc3d28c382c8d0cbbada56d25e97a01c201c2d61f7f9ac8c0bb5a46d23608df3595a6b0fbfdacc2de0330a78191817018da40ca691c0610ee0343034d703,
n 51 8 [29,13,1,5,3,4,2] 0x2c7ec30022fcdb0c163f64163f3985f78b3985f7292c2fbb192c5f784e15d884e28c2138436109ccc36109ccdd084e174427058fc47d686c90bbd0c460b1fb20022f92022f96c3c0f2417ddd5f7145f704270509c01c427058fd90022f993fd9058fc461e0792022f86c045f243c0f0d82fb8abee045f6b17dd09c08bed0022fb5a4c008be079f4981ff782c7ec9170ee2322e1dd9058fc460022f86c045f243c0f0dafbd9a98084e00008bf661dc16166060b03fef17dc00427,
n 51 8 [13,0,1,5,3,4,2,10] 0x2647904ffc6dc38da41b7e4b8748d81b7e2f3e536e1e6c045c013bee28f3c5e5163ce5c8a4b63498c9652432dc201c382bb25bde75d872086ccd2330d84933742505d331422e0098239e1602e8792180b85e4165b7b49ecb6169058b1ea2285bb10070b082c01e20805e7098772f3870e1b70e48771b07729845c130ee2803870ee0b13ede098774404fe02778179d764b71eebb7ae4b870db8725eb86e3394c70e885f29c67165bb8768193c20327a4c1d1e160747a4c0c9e0b04b7,
n 51 6 [13,0,5,15,4,11,16] 0x16262e9284724b71745dc161aeb695b48c728c38401c11984cc133032a981c980e20636903336780fdba47030a9954cb271938a46d237d62347fb7355,
n 51 7 [13,0,5,3,15,4,2,11] 0x19496c9230e705c4809e46862eeb695b4c4a62e5231e178a904774200e091ed8233099823328c3c980e2064605c0636907701a181954c0d2381864e327102e4605c8d23691beb119fd0d4caa65355,
n 51 7 [13,0,1,5,15,4,2,16] 0x194942392e63aee94699ee7161aeb695b48c728c385ce8c11984cc1332c4c5c160f1e17a295b885a2100f1032a980c1dc063690770187748e0619301c54caa653cee679dcd23691beb143fe2cd938c9c55,
n 51 6 [0,1,5,549,3,4,2] 0x4e439cb91ae2a5e647923ce9a74d25532a9873060a46dc639461da099c725dd148d396262e168a4c201e202dfe406a80caa6a80d501864c071,
n 51 7 [13,0,1,5,3,4,2,143] 0x6525b248c39fa2918d715208e6608cc8f6c11984639461c2d121a295b896262f1080788980c1f3e064605c0636901954c0d2381864c0714fcf85ade0f9f02e4605c8d23691b532a994d938c9c55,
n 51 8 [13,0,1,5,3,15,4,2] 0x25873794db0d2cde7119d63cef11de76401c7c9038f96c1b7e494e65f723079ccb91496c693192ca48203857667728c3904366691986c2499e77330897073b84cc4b8cc31c250431ccc5888ceb263788e3944b6f693d96e24802fbc07897dc677073b803c4103643b9183bb206230071f0d81c7c9031b077130ee060f9f01898187703e7c5f716fb94c0c500038f8774981c406930ee8a8764038f97bbd950e23f4e481c7c36071f27d386c7583e7c062f038f818bc038f8bee2df729907173b81c7da0aaf08155e930317c4062f4982abd10677,
n 51 7 [13,0,1,5,3,4,2,98] 0x6525b248c39fa8b7516ea5e61007048f6c11987a0998590d121a295b8f1747b10807896e7c06601f032302e031b480fa58e91c0c3260388571590d7c0b918172348da46de382bf4d938c9c55,
n 51 7 [9,13,0,5,3,4,2,11] 0x3292d92461cee2f1748fdbba9798401c123db04661e8267260388191817018da407d2c748e061938c9c40b918172348da46de382bf4d541646862eeb695b48a01c201c2061dc0c862e0f2b43,
n 51 8 [9,13,0,1,5,3,4,2] 0x4b0e6f29b61a59e9ce2f28b39f72e92cbee041f25f490aeca6e51872086ccd2330d84933743160ba668b888c80e4b1f11c72896ded27b2dc4917de03c4bee29b834dc01e2081b21dc8c1dd903118020f86c083e48186c5f776fbaac0dd00020f8774981c406930ee8b2764020f9973d964e23b6e48107c36041f26db86c5f776fb8107cb5be41dda6e041f6811bc20237a4c1cbf10397d26046f4414def388c80e5ecf11de7640107c9020f96c1b7e4e7780e5029b834dc01c4b8217dc13ff018473c3b8239e0309ff83b8020f808de041f1584ffc046f,
n 51 6 [0,1,5,3,601,4,2] 0x9c8e711e48f3a69d3497355c5482394c398305236ed046651878e4bba291a70b47a396262f10807880b7f901aa07501aa6b032470b79303067]
def nb44 : Array Node := #[n 51 7 [0,1,5,650,3,4,2] 0x2485e6f29b2174b251e78bca2c79cb91496c693192ca490d7c46057f6400036f2406ded332e4907140ae9e0f148394c206e03afd40be06e1c821b3348cc36124cdd094174cc508a3fe01cc0be00e65af84664f9311a1e48623936400dbc901b796e4d243164fa93150dd9303d7d0fa390c037f93e8e9300710e108700793040d90ee460eec819180c9a8daa4818d80ca6d653594c0caa85bde069fdf0185b9f54fdfaae303080dc750aa93034301a4ea43,
n 51 7 [13,227,1,5,3,4,2,11] 0x73496c9230e758e2963a2c54bcc200e091ed82330ac728c3a246865dd6d2b692ac72ac700e100e12dcf80c8c0b80d2b6032a981a4701843b80d0ea01bfaa4605ea9559ba9954cad54037f54037f03,
n 51 6 [13,1,5,3,283,4,2] 0x1390e703c9180d3a6065c8423c5482394c39db046610309238c728c385e4bb82d234e06882d10b1edf82e202dfe6a9559bd40d9608df3594d930b067,
n 51 7 [13,157,1,5,3,4,2] 0x92179bca6c85d2c9479e2f28b1e72e4525b1a4c64b29215d80ebf3b07aec3904cdccd2333370926658e128258e6628588d0f2431185b2024be48497cb6169058b26b1d26285963c980385841600f2608188c3be41dc4606c8092f92125f6981a406282664af140ca625c01c0c20300712e0877218001d83c46ca7f640497c9ab37549092f99bd4a6d653594ea29443c24beda85549824be125fa4ea0b130483ea03,
n 51 7 [13,157,1,5,3,4,2,11] 0xca4b6491873ac714b1d162a5e61007048f6c11985639461c1646865dd6d2b692ac72ac700e100e1300f80c0b9180d3a60353281807032474301877a8497ea91817aa5566ea65532b55092feacb,
n 51 7 [13,0,1,5,3,4,11,16] 0x32462d2f492c92da45738b0d74b4a5a4cc1198038233099826646862ee0b5b4ada5edc785e43080708191817033ce0373031b480e2c757e0691c0c21dc068605c8c0b919e7733cee691b48dbc78b238fc5b48c8f2243d0d5,
n 51 7 [93,13,0,1,5,3,4,2] 0x12461cfd2373752f3091ed82330f4133890d14adc78ba3d88403c40c8c0b80c6d203e963a47030c980e205c8c0b91a46d236f1c15fa6c9c64e2ab246e6b695b48a01c201c20b4388184cc29e910f0ae56ae4f,
n 51 8 [13,0,1,5,3,4,2,11] 0x203a406de95b06df96c06deb6906df9242f36469b217488fa617fe96fb8a3cef2f57dc5e723459563e2ca46292d8d263259490cd7080712e00f35c03844b8206e4d7bce06e12304366691986c2499ba1282e998a00bcf01d0cbce006de480dbcb6869218a4b1f7498de2a1f48600e21c210e00e860981fc4cc37e060f9f018981983fc0f9f030170ee460ee02e06230036f0d80dbc9031b0194c85de2900fca60628000dbc4f4781a180c4c0c3b90c2b80dbd3cbe037f07cf806fe036f01bf8036f179c4779c05c7b88e4b92036f0d80dbc992e1b78e53006de5d8f29bc7166b80dbda059f080b3e036f02cf80dfd0c037f01b780dfc0b3e4304d7,
n 51 8 [23,13,0,1,5,3,4,2] 0x4b0e6f29b61a5929ce2f28b39972292d8d263259490aec0027de75d872086ccd2330d84933742505d33145e780e865e70052f240a5e5b43490c5203f58a87d218038870843803a18206c87773077640ce600a5e1b029792061b1d62f594c0c5000297896ff0343018981877218bcebbbcec8f75de37240a5e1b0297938dc37a5ca6014bfaca7a5c50027814bda057f080afe052f02bf85abd0c16af029785abc0afe4300013e6bc0723000a5e4814bcb60dbf26fb8a407eb16fbba0009e08013c01c4b82179c13ff018473c3b8239e0309ff83b8029780afe052f1584ffc057f,
n 51 8 [13,0,1,3,4,2,6] 0x4b838748cc1c38d8cc687e904179db6bcee1c93814650fbff466519870fbf94660bcedb5e7a326e2f38687e4b0fbfb19270e4b0fbf949518038028c105e75daf3b6c5e7038724e1cb600a37546283efee888e001c382f3b6d79d762f381c386ce1c900518aa32983efe284b1f86857898182c17c7c5e7070faddc3b40179db6bcee1c843e2f38687e49c386ce1c90d0fc360fbf94c3875194c1c3f374983870127a4c17c7c0097,
n 51 7 [13,95,0,1,5,3,4,2] 0x491873948c6b8a9047091ed823308c728c3812fe460b48d3b8b942c0382c2064605c0636901954c0d2381842c061dd973234b4a5a5d8b284cc2668877030ee0605c8c0b91a46d236a65532b4546f08b3c2ea1167801be02ff,
n 51 8 [13,0,1,5,3,4,2,16] 0x17dd204bf4a5836fc9604bf4b4836fc93979b734d9cb800bce0bef164b2fb812fc9716499ef7330897077b84cc25c3bdc26f728c2e6086ccd2330d849334870c58290e668b0b2f3785c603a23cef885c070b179dcc86558f430b730596ded27b2d85922fbc5a2460f885a2e200e16105803c410313030ee45c1dc4c3b81917018f3877730771e703398025f86c097e48186c5f745df713204f81a2c00097e1dc160710182c3ba27dc097e56025f9db812fddb804bf179ce779c79c7b9cc00be4812fc3604bf2400be1b17dd177dc097e895f20e8bdee04bf6877fc20effa4c5f7e1617dfa4c3bfe0b06f7,
n 51 9 [13,0,1,5,3,4,2] 0x5e76182679b61af3b2bce73bef16c99bbe2ce6bcec81b7e4bbeec6493392efb94912e15d80973387aec04b8436025ccc36025ccdd012e1740975e71199c7d0d932d7a188d79d902672499cb606df92bee297cfe2e97f7e22afbba012e084b803812ebcecd9877119773c3bb2bce2302670d9339206df86d7dca7665ddf14bbfe5e2f29afb8a00133808e7807cf988fc0c16027febcec82674c3fb2bce23036fc92670d9339206df86d7dca6099d2d7e535f71425d33b4133f47498267017fa4c04ffc0097,
n 51 8 [29,0,1,5,44,4,2] 0x1437b0c403f36c9579b61850dec850dec9578b119578b64286f118403e4957630d9576324201f0d804d909aec313ed64201f0d8627ccc90986c026e8627da28abba189f3314026c84c46001324265b0098a001374189f342b8582b334189f04286f64262309b2143788c201f24261b0992100f86c10700627cd5982026d6084af781abf809b5a20131184d9000986c2648403e1b041c0189f342bd582b334189f042bd582c0d5fc2ba982c2abbc0107,
n 51 8 [1,5,3,44,4,2,10] 0x991831a78263620af4b23826910578db2381a3b209cd8068e23380068e099d9a3b21a38415e484c36132420af0d84cd6119d4cd623381a3b268e00b78467532588ce1325804ca9c02746100099ac0d1d93475d8a53dac8415e1b14a79992130d804c1dc529ed1d8ab83b8a53ccc7608ce53467558a53da530995c400266b034764d1c05c0026484cb60132b4300098ec119d568ce53119c000e7cac2cd0a53c1,
n 51 8 [24,1,5,3,44,4,2] 0x1a388cd1d860068e2334739868e16cf92130d84c90b67c36068e2334739859753258b2e1325804ca9c00d1c4668e06e23ff688c2d9f0d88ffccc90986c0260ee23ff68ec55c1dc47fe663b059729acbaac47fed2981a39ccd1c46001324265b00995a18004c760b2eab597298b2e000a7e56166847fe0827900b67c90986c26485b3e1b04c0c0165c4dac347165c04c03fe0809b5820260eff4404dad1]
def nb45 : Array Node := #[n 51 7 [340,0,1,5,44,4,2] 0x1e6c39b1ae9b61f986b801bc35e2c8d161ae006f118a30dd1bce2c36d5d814ef2b5db46b9a1b00fe600e1b6bcc03853bc2cded8b3429ded00e8b0b118871ae10e230b1ae0b2dbdf99ecb616f30ac2d161588745c4d0b082cd8820ac46561af89c46643f79e271b62779990fc366c70029de0853bcdc4e16270580568a988c3cbe1ae5623531ae532dd1bcc2b537983bfc995f538b29800de357f45a99b561559aa60d582d4e25305d5a215a9b13856357f627,
n 51 8 [0,1,5,69,3,44,4,2] 0x4b0e6f29b618056232b670b88c5186e8c9ece1b53399b1c5635d4f253259b1d47e6a6482cda388cad92b11b47672396e8c90af2392159572b130ac7594c56636fd8e53363b5763772b5db72686c03a401c36d2403b7700ed12e6b7768070976aac6efb1d5600a5c2c4621f210e230b64519215859215858379e1588706f3c6c755ec729800014b82b1195b2d623351f92d6366b24d47e1b006c7b36b363b584c02b03bfc3770076ee6b58073582c02b087,
n 51 8 [0,651,1,5,3,44,4,2] 0x4b0e6f29b61a590b2fb2262313642cbe2318d792261b1324635e1b5339830df1339a9e4a64b061be264b02606078026c89aedb934366691986da499f599802697df19aac2a60aada530b2f88d0f24311802648996d0d2432b43002d7c0c37d5630df29a1d590cd10e1087350c1026c8980b802648996f239201594c179f5605e794c83aadbb9aa5c252e6b770400b5f6b644c4626cb588c635e4b58d9ac918d786c0030df136b03ac104dac1016be18abc0016be18abc00b5f,
n 51 7 [0,1,5,3,4,652,2] 0x131189b23dc4696180e1f099d74b203ee5398c96f133997228b1df56300f5587b3e51e4f8a4b63498c96009b226bb6e4d003bc225c15d768973429ccd2330a76a4d5584a0aada2bd88d0f24311bdb28629dfbd8187cf60f6f800e1f2403ee2bdd59ec54355bd9a21c210e6bd8206c8988c4d90323018ad7f5e8ea872de07d1c06484d5240e1f0194daca6b2981955340c20336a0826005a1f,
n 51 7 [30,180,0,5,3,4,2] 0x48033f3794d8033e964a731bd9e26732e4525b1a4c64b004d9135db72686d13a489c36d49aab094155b4503644c4626c819180c9cb1b659206360329b594d653032b2cd03080cdcb040988c4d97b1199725ec6cf649970d975fd56f653daacb33e2bd822b5182f6681bdbe64bf35bd80cb388d0f2431180015aad537e2a1d590cd10e1087350c243018026cb0157,
n 51 7 [180,0,1,5,3,4,53,2] 0xbbcdde46f2a0e497235c5558a63299e6ecccd1b3336f565ab29190f28610e431b3677172d5807332270323c81a617c0600cf036580ca51d9603cbfae036bc91e48c94debae144f8d8a71b76acac1ccd839982d56b03,
n 51 8 [180,0,1,5,3,4,2] 0xffec3070fcdb22736c301ffd901ffce60101e158d70040794960080f6325800ad915aec309ed640e1f0d8613ccc92c179986c309ed240080f14080f558613da280ffe2315b215a180ffec815961fc902b43240080f558101e2804078027c7815a18202b118ad901ffc46070f9227961b13cb240e1f0d80101e28101e530080f0613cd00678182260668309e082e378000d6f80ffec8ac462b6407ff1181c3e4815a5e3c90387cb60101e00035be0c27820574608309e6813004d8f000080f,
n 51 8 [180,0,1,5,3,44,4,2] 0x12c39bca6d869640ffec8988c4d903ff88c1c3e48986c4c9070f86d4ce60203c4ce6a792992c04078992c098203ca009b226bb6e4d0d99a4661b6920033c0130c278cd561530556d2981ffc468792188c013244cb600132b430080f558203ca687564334438421cd4305ad9131189b2d623070f92d6366b241c3e1b000203c4dac0407b59a0033c136b042e378984f04dac8604c4626c80265b13272396c16be561a6f1363c41d560eff2982f3d5641ca6ddc10ae8c16ee6815702f3cd600080f,
n 51 6 [0,1,5,335,7,2] 0x14c154f8bca2c154f004d913017f36412be53f3ebcca612bf7409b226bb6e4d742a60bad298400ef6f99a6b7f85e6f9c468792188df3b286537cfd3e729a1f48608ef9fccf9c11d0de6f9cd10e108735f38389d93b231db389c467653c4fd627299df476f3c4e11d89de67608f89cd0ee1077371382004e09e273e7,
n 51 7 [0,1,5,44,43,7,2] 0x4d913398026c8988fcd920e53f3ab7994c83aac23b2262313642388ccb94c23e982394ccbb4c1300ac4cc65e04d9135db726aac2a60aada530d18402b7999d18717c013047026c8988df3b215be75580fb802608e0098471e000f7856f9c1c4ec8988c4d9c4e2304f13b4c055c1300ac256f23b80007fc13c4e089a2f15b5e09e273e7,
n 51 7 [0,1,5,3,335,4,2] 0x2db0e6f29b61adb204d9130171eec8f5bcb6300f0da46bcb6359f0da99ce2f28b39a9e4a61fff5303ffe31af0fff98cbd4d6dd0bebd4c6c5e53252ffa279f813644d76dc9a1b335b1986dab60801ded12e6a8c212ed742a60bad29bd88d0f24311bdb2865b7b1b3d96d0c6c864a47bd811bcf64787a1869bc86537be9eca686ebd9a21c210e6bd82d6c9d918ed96b119d96dac6cd65b3b1b1d92afed604df3599f9e761daf1d94dafa6b299dbad66877083b9ad608013826d67b,
n 51 8 [0,1,5,3,44,4,43,2] 0x9b2262368ecadb0cc8e131ce0ad0dd6c0bcf5cec8988c4d95ce2304c02b134b3f8c8ed3c8e5b32ed3533991dc4ce6a7955c77ab5320e538eea75620ea71dd4c8ef91e3b952fc09c7728026c89aedb9068c20159bbb5a666b63369b4b66746660099abb5561530556d29813644c46f6c8032395bd991c2b004c0e6f11deacf65323b8003de15bd82d6c8988c4d96b1182601581dfe323e99acb664700477136b23b8003fe09b58225c3c4b8f826d67b,
n 51 7 [0,1,5,3,653,4,2] 0x4b0e6f29b61a590262313647b88c7ade4a763c365a1f246b3e1b29cc146f899ccb914960a37c1c3e4b2a450133eac601eab02f3ca1e4f813644d76dc9a1b3348cc36d49a27c7844b82310fb44b9aab094155b457b11a1e486237b650da6f693db4d0d2431363ded2c9e7b227bd0d38de4315eeacf62a1aadecd10e108735ec103644c4626c819180c96b1b35920636030adbdafa39ac0b5f03e8e0329b594d6530315acd03080cd6b0413033d826d67b,
n 51 8 [30,0,1,5,3,44,4,2] 0x12c39bca6d869653bb2262313653b88c6470de4724cb86d4ce64371339a9e4a64b21be472581386e5004d9135db72686ccd2330db4933a333004d15daab0a982ab694c09b226237b646472b7b02656587f004c08bf10deacf65321b80091f466bd82d6c8988c4d96b118c8e366b24c8e0086e26d64370007fc136b04325f8952f04dacf604d91311b47642b027d69daf004c08bf10dd570dca641d56ddcd52e129735bb82191c0bcfeb05e780266b,
n 51 7 [138,0,1,5,3,4,2,11] 0x6525b248c39fa537521ca6979998038cc8db636334f54faa60b23432eeb695b4a9f54fa01ccc0399b580cd64605c0636901f451d2380cd6036b0ae2b94e05c8c0b91a46d2362a9f5a4fc78ad0d56b03,
n 51 7 [0,1,5,44,4,11,16] 0x41ca635eac35ca641d5692174b532590ba54c93975b1ae5b397486b8f729c591a2ca63dc460980562755e2c9130d8993161b6aac2a60aada530d18402b0d7686ccd2330db49334876c59a90e668b2b29a1d590ca656ab000992265b43242b004e2c86688708439a860826d62301576b0d708bde09b59ccc9de4b58d9ac9327786c1e39acd1d5f8209b582182fc22f7826d643]
def nb46 : Array Node := #[n 51 7 [0,1,5,3,799,4,2] 0x258736469b61a44637df0174e6788d3e3e02e00992265b32e480b2f88c2cbe20dfaaea6465325820df1325a9a5d0913d4c739e533577fa19af80b2f88c2cbe06ed2334366691986da90529da25cd518425dae854c175a532ae2343c32188c013244cb686480ab802cbe041bee8837ca687d219a21c210e6a18202cbe230b2f80bd44655c9a8daa49570d801380041bfd3594ebd54d0019e09d41002704ea43,
n 51 8 [0,1,5,3,44,4,2,11] 0x15e48c0bcf489a56f2396c4d6d391c92179b234d90ba44609805626dbaf0d1c46d1c05c7b88e4b92261b13264b86eade3d5a990729bc753ab1070d1c46d1de3909fd4c8ca64b1e38992c09953a980b3e1a3080566ee1a388da381bb48cd0d99a4661b69266625f33004d35daab0a982ab694c01a38ad0c013244cb6864856009820fe1e3aade394d0eac86688708439a8608260aebc136b03bfc34711b470176b11982bc96b1b359260af0d801e389b58f1dacd201f8209b58218e3c15d7826d643,
n 51 8 [23,0,1,5,3,44,4,2] 0x12c39bca6d86034761b47647bb0f1b92261b13271b86c34765a39cd4f253259a5c4c9604ca9c068ecb475db72686ccd2330db4933eb33004c004f6aac2a60aada531a38ad0c013244cb686485600981d9e34baaf4b94d0eac86688708439a860868e7368ecb59ccbd7e4b58d9ac92f5f86c01a5c4dac0eb04136b04670f89b3f04dac862b23004c9132de47242b004c0ecf1a5d57a5ca641d56ddcd52e129735bb82068e1580266b,
n 51 7 [0,1,5,3,4,2,654] 0x1f636bae932e489a46c65d272f3794d9cba59e813fe000daf5339c5e5167353c94c9604c3c4c96a6499836bccc06d78627f33244f8cc1b5e66036bc0fb0d99a4661b01b5e66e80daf0987ba66530b2378a747d11585a75bc1602e8792180b85e4165b7b49ecb61690594e3d44a616ec401c2ccc1600f119818467e001b5e0364edcc76c81b980c96b1b359206360329b5f4d6530374036bc6609b5999ac160710182dad1,
n 51 8 [138,0,1,5,3,4,2] 0x281ec3058fcdb22736c30503d90503ce617de439cc2fba992c5f728fcc5f76ee66bb0ddc28ccd902c7c360ddccc360ddccdd0ddd7ddd0ddc140f11f5a1b2625f43118281ec828c95196c0b1f2417ddd5f7298bee06ee333770070ddc140f644c3b88c4c3bb20a0788c0b1f244dac3626d648163e1b05f77437717dc0ddc666ee26061bb84e778464f898182c17abc140f6428d3a1ec8281e2302c7c95186d4648163e1b05f774037700274663af4428cad104f8f0ddc005f7,
n 51 8 [138,0,1,5,3,44,4,2] 0x25873794db0d2c8503d9131189b2140f1182c7c9130d89920b1f0da99ccbee267353c94c965f71325813befd0bd5e66bb1bb89aeccd9058f86ccd2330d80099bb8cd56377beeab33298588d0f2431185e4165b7b49ecb6164800cf004fac86538d5a2530b55c401c2ccc1600f119b5b226231365ac460b1f25ac6cd6482c7c3600bee26d65f70ddc6609b5999ac162327c136b440988c4d9004c36264e470d8ddc0beeab037702ae52e89582cad152e0b1bb805f7,
n 51 6 [84,1,5,44,7,2] 0x28e3af3794d8eb9476402bec9d918ed900af88cec51c02be3600af8a39d86c5baec191789aec5bb200ef558b728e16eab0645e66aa6fc0e2dc02be16e322f16e6600af8588d0f2431185e41628e19eac19c51c2eac8600af859d82c015f431d8670070b16e0b0070ce16e04d9135df9b2095f55800c8bd043e063f80645e0067bef305895bc3384ade0bf3067,
n 51 7 [84,1,5,3,44,4,2] 0x1b61cde536c31b66ebb276463b66eb88c2513c3633df0a73b0d947005bc03b789802de51f228e076f28e01dbc67be076f27bf81324b3ca38ec5baec1faf89aec5be42dc366736330d8b74d99a373ccc5b9d85b8fd7c5b999d8cd562dca385baaccc51c2c468792188c2f20b69bd8d9eda6161b0019e0098ec2c51c33d58338a385aac33803858b7058038670b7026c89aedad94d87853b58d9ac29d1d7e1b410f818fed67620eab6b28e6b5590714707ebe0067be6b0583bfc3381dfe0b6b067,
n 51 7 [0,1,5,44,53,7,2] 0xa67398f94c7398026c89aefcd920eab0009bfb1b2262313658c4665ca6c63663299971b26779b18998de699c4c2399aec09bf89aeccd9a35599a98cd5604dfc3238cc26ff81c0a1ec6028784dfc047e66630b11a1e486230bc82ca71ab44a616ab895c42fcc1656171f32198c2c5a1e0b31a185a1f10070b3305803c46789d9131189b389c4609e270d80ab801ff028c4c9efe7570026fe3304f1399b1382c6a5f82789d1,
n 51 8 [0,1,5,3,44,4,53,2] 0x26c89aeda3b236c398f94c7618db206ef99d9131189b399c46007fc0a3134ce32386f238539970da99cceae267353c94faba9d590755f57ab5320e53eaea6757c8fd5c867e04d09d4c199f335d8ddc4d7666c806470377336ee66c1c4b983b7760e6625c66ab60ea660eab33298588d0f2431185e512b885a97059585c4a5c2da6f6367b69858d90cb05e8600983a9e16538d5a2530b55c401c2ccc1600f119b5b226231365ac46007fc0a3132c0f8c8e366b0a7323803ab89b59d5c37719826d6666b058919f04dad1,
n 51 6 [0,1,44,203,4,2,6] 0xca426dc9831273425383db29a5e6118e30e31f6e0c31c6d231c553e6e1a47a27460f6d148d385a35631e262fc6116e6bdb836b48da46d4dac51c07271067,
n 51 5 [259,0,1,4,6,16] 0x5582a6953f324236ea68d5c4289d148d3818c71472470b7031b481beb8338aa631c2666a46d237109c782d56b03,
n 51 6 [259,0,1,3,4,2,6] 0x652136e4c1893a9aaca7065b2f29a5e710a2744868a469d4d1ab2470b703db83018da40631c51df5c19c2666c1edc1eda46d2362a98c78a182d56b03,
n 51 6 [0,73,1,44,4,6,16] 0xab054d2a7e64846dc553db09984cd23691b5346ae2144f148d395a24df6d4f6d4cdd34e9a4b65e194793705a9b58a3f1842dd23691b01c9c4339acb39e328f6b,
n 51 7 [0,73,1,3,44,4,2,6] 0x19484db930624e133099c1edc1eda46d236a6ab29c191e7ca69798b10a278c1eda291a72b4422fea68d59bb707b707a69d34a437c2d3f08bf9c7532e5fa982f8c22dcd7b706d691b48d80d4daca3c9c4339ac8dde2d3f6b,
n 51 6 [0,1,230,4,6,16] 0x19aac045e5008bd56662a4c69652598d25246636595f0d8cd2595f4842bd564dca26eab49478a0013244c29c9b92162c6ad1142d5710070b3305803c466165b7b49ecb6169448dc2c9b82c571137a94daca6b29d45044704ea332ae4d46d524ab86c111c0041ea82f2e2cb05d51]
def nb47 : Array Node := #[n 51 7 [0,1,44,4,6,16] 0x71c01bbc01c713489a4323e96530927c4fcc04d2330131b198647d26868e124fb6c034701326e330132c4f8cc191f24261b09920c8f86cac2ca6124faac249f299585aacae26874e5616691e7e20804c90996c02656138f000989b809b5b6c0157026fb0404dac10647c90986c2648323e1b071c00ca3c1617c04dad1,
n 51 7 [0,1,3,230,4,2,6] 0x235f48cc6c4e9e1b19a44e9e90109f4184c93a506015741897db097418026489853a0724a020f2d599aac041e61ca330109f418427c041e589f2c18a4b63498c96548a11bfd588efd5607ff942b2f8803859982c01e2330b6da1c190db617060b2dbda4f65b0b4a246e164f0f058ae208bf858b1ab4450b5582238275198084fb6c213e83ab6cb6fe4d46d524b6fe1b0447000083ca6b29d4aa82f2e2cb05d51,
n 51 8 [0,1,3,44,4,2,6] 0xddc04d2330131b19871fd2681a3a0c1324e1a38137d8cc04d1b5e3303476d9a3a0c347071fc90986c264838fe1b38ea6081c7ab041c70347419a39c722d781c75325838e1325804ca9c11bbcae26874e56166a29fe2081a3a0cd1db6001324265b00995a18004c02af01c7558e394c1c7026fb0404dac103476d9a3a0c347071fc90986c264838fe1b0001c7136b071c0b4fc1823c04dad1,
n 51 7 [0,1,5,44,4,6,16] 0x83aac000dde9134a5a992c4fcd2a649cb8d8d70d9cba435c7b94eab837557298f703704c0a3130117d57244c36264d570d95aac0377871c03778d1c0647c3601bbc4c3604d55c037795755700dde16538d5a2530b55c4ae21635c16561710d70b2dbda4f65b0b490cad0c013557074e0b2b0b00dde09b581b80abb586bfd9cc136b398647c96b1b3592191f0d871c006ef05180dde6b058585f04dad1,
n 51 7 [0,1,5,3,230,4,2] 0x12c39b234db0d2231befaec4b9184baec013244c29ccb920213e23084f8083c045e5231496c693192ca9147f2fab450faac1c0f28565e66bb046be109f5d9988c4e9e1b3348cc3608d7ccc46bed046be0109f19aac11af8083d566628588d0eec86230bbb0596ded27b2d85a512370b4b7782c571045fc2c58d5a2285aae200e16660b00788cc0427c46109f5dd446274f26a36a92274f0dd4935f04e9e00010794d653a8a046be3304ea66a82f2e2cb05d51,
n 51 8 [0,1,5,3,44,4,2,6] 0xddd22691bc8e1b131b4b23868ebb09d074aec13028c4d24be1a381bb475d8f703740e48986c4c940e1b5338ea75641d5671ead4c41c3475db4738e45cf53bb2992c38e264b02684e001a381bb871fc36377130d8ddca3004c25c1c7299c7558dde25710b52e0b2b0b894b8581ba1dd90c0dc2eec165b7b49ecb61692195a1802601578594e356894c2d560e9c16561637704fec01ff04dac4dac34703768ebb6b0370e3f92d6366b2438fe1b001c7136b0e38ddc1466ee6b058608f04dad1,
n 51 8 [33,0,1,3,44,4,2] 0x1a3b268ec300347119a3b21a386c9e484c361324364f0d81a3b268e7300007a992c0003c264b009a13801a3b268e23000992132d804cad0c002617f780001eab0003ca60001e068e23347643470d93c90986c26486c9e1b0000003c4dac0003c24b7c3703c04dad13476ef060ddda1b06ee661b06ee66ddccc1bbb5bbb41bbb5560ddc2ab06ee1058377682c1bb85bb841bbb5bbb4377,
n 51 7 [0,1,5,44,4,7,129,2] 0x47923ca9e5cd4d57e791d74372db191e58d225e6312b78aa6f4ec608edca0c029e684dfda09a336999a671c91c416a713ef1f33e76345359ed0b6389c8f389cabb13895bd4f138a381a3fe6897f01b4216f271067,
n 51 7 [81,0,1,5,44,4,7,2] 0x55e435fcf23ae4b191e58ddab5b7630476e60cd04d19b4ccd338e48e21f1f8d5c7ccf9d8d14917b42d8e2723ce27abc4e58e068ff9a353c06d085bc9c419c8f247923b9197e2567b1b42d0859197e2567e27,
n 51 8 [0,1,5,44,4,7,2] 0x9b213398363ec8363ec3191c133ae0d8fb208380363ec84c4613641b1f11809b189940064704d8d91de6323804d909aec26fed668daab09bf84a74615584dfda53064779b2390cfccc0274666001331804d90988c1b1f65465345bfc5568b2f894d46ab064779b23952fdf3804cc6001302ffc0297519a09bf820d8fb2131184d906c7c4602789c4f13800abbcc13068fb23bcc647041c00007fc04f13820959e04ade02789d1,
n 51 8 [0,1,5,44,4,2,16] 0x107013489a42f7e96530797c4fcc2f7e92981a386b9a39cb8068e0f2f89940034704e2cd1c35c34705efc90986c26482f7e1b15aac0dde12983cbeab0377b4a6068e1ae68e45cf22d781bbda1ae0bdf86c0dde66484c360134870377b5162ae90e06ef3345958594c1e5f5583cbe532b0b5581a386b9a3909fd0c0026484cb60132b430009a2c02972b0b3406ef0404dac4dac01570347399a386b868e0bdf92130d84c905efc3600838099027c10136b0418f7c1063c04dad1,
n 51 7 [791,0,1,3,4,2] 0x163e9618031fe63b0c031fc30bea67300c2fc873980617d4c960185f63258004d909b6d75d90031fc902c7cb6018fe00c2fba0c2f94c445f7575d909b6c26caebb6c00c7f0d80c2f8063f8030bee830be531117dd013034404ea8804db6136575db60058f86c0b1f24031fc069fc00031fc01de144001ded441117c069fc002603,
n 51 8 [0,1,5,3,4,134,2] 0xc3f6426232aeedd9030fc46061fb0c64704ceb8187ec826360061f9cc527099cc02749ca149d4c96149d8c9600136426bb009d1a7b3c002612e0c8e4b23853869fda4829394d49d561a7f694c026c84c460132b4300098065e0c8e4b2396c647052755a9394c52700073f519a0d3f82061fb2131184d9030fc46098180c8e09d4527191c149cc6a4e53149c0007fc04ea081cb7845df809d51,
n 51 8 [317,0,1,5,3,4,2] 0xf0fb0c323cdb0c1e1f641e1f3987ee133983f7537eea60fdd8dfbb18004d909aec563ed64191d36c8e1b158fb53607ee533f7558ac7da53009b2131183c3ec832386d91da632381fbaacfdca61fb8001f7a8cd0ac7c10787d90988c26c83c3e2306470d8275191c0fdcc67ee530fdc0007fc04ea084b9f848b7809d510787d90988c26c83c3e2304d2007ee633f72987ee158f9aa31980989719809959ec04c117e7b191c003f7,
n 51 7 [473,0,5,3,4,2] 0xffec80ffe42e0003ffb20459e00acf292c0159ec64b078f949001ffd901ffd76001324266ce2ae480159e28159eab03c7c5001ffc4603ffb22ce231572413cb09922ae6ce005678a00ffe078f8a026060809e582003ff88c07ff6400265b09922ae5b002b3c502b3d56078f8a8de2082370b0403c7c08b3c002603,
n 51 8 [0,1,5,3,4,2,691] 0x1dbb4723046bf04c6c00edc65c0d1d93473970d1cedca9c00d1d9347398467532588ce132588ce76f46660076e12e068ec9a3aec1b5ed64205f0d836bccc90986c1b5ed24119ca68ceab06d7b4a676e56ce4f003b700cbc0d1d9347017000992132d840be48233aad19ca62338001cf95859a06d78276e05df801a39ccd1d90d1c205f24261b0992102f86c119d161a388ce0261dc10136b041df7c240fc04dad1]
def nb48 : Array Node := #[n 51 8 [656,0,1,5,3,4,2] 0x347119a3b0c00d1c4668f65e2c2cba992c5970992c5970347119a381b8c5fda230957c36317f3324261b18bfb49059729acbaac62fed2981a3b0cd1c46001324265b0957c9059755acb94c59700053f2b0b34317f040d1c46099d868e12af92130d84c90957c360b2e8b0d1c5970130ee0809b5821867e1203e026d68876e012af92130d84c90957c360b2e8b00d1c04e8c6602625c6655d209e0b1590c04c1d9e430d1c00597,
n 51 9 [0,1,5,3,44,4,2] 0x68ec3c8f36c89cdb0cd1d9347644d319e23132227b268e23647244d965e1b1324d792c8e1b3473981072cef9cc083a992c083a17bc96041c68de41ca068ebb6ee861f650cbe800f5db776b2c8e1b6ee664a01bccc36ddda4a517ccd285e66ddda12e13232fb5bb9984b808394c41d56ddda5334711a03bd0d9407fa188cd1d96472d9fdbdec9376fbd96d91c949f7a1a4f3d0c02d7c26466f0b49dfa18065e020eab10729820e014b9fd3c2cd37704d1d9133faf88c4cfefec9a388d91c9136b0d89b592c8e1b0001071a37b5820e6ee6977fcbc5e089a2cfcd3770402d7c03bfc4cb4de0b00bcf,
n 51 8 [29,0,1,657,5,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b00ad92b5db72686ccd2330db526ba1282eb4554ec959ccad954e73b0e4815c2bb0e1b20e28303dd00df8a41dd84e6815c2b84e08588cad9159770bc82cb60570ac2c9001bf74037e285ba35bf342c20b346b7e0800f3e0ac4656cb588c6cfe4b58d9ac91b3f86c002bb59b660d99ad61358099e000f3e6b058001e7c1588cad96f4788c6cfe4815ecc91b3f86c1dfe15d4c0d6fcd02bd99a35bf04ac04cf0560b001e7c001bf,
n 51 8 [29,0,448,1,5,3,4,2] 0x4b0e6f29b61a5929ce2f28b39972292d8d26325949015d90aebb6e4d0d99a4661b6a4d742505d68a16230aec82b9770bc82cb6057b32d859201adee835bc50b746a3e685841668d47c154e230aec85711aa766c3b4c0af66d3b0e490714181fd0303c520eec2700752ed29700784e680099e02b88c2bb2d623152f92d6366b2454be1b000aed66d983666b582002679582c00099e015b215c4615d9124788c54be4815ecc9152f86c179e15eac0d47cd02bd99a351f0402679582c02678002b,
n 51 7 [0,1,5,341,3,4,2,11] 0x3292d92461cfd15d458a904746e5d1f21d782b91817234a5a52fa5298573613b48c1b9a936e697ad041646865dd6d2b692f4a4308721843a1b580cd64605c063690194b1ea033580cd6036b,
n 51 8 [0,1,5,341,3,4,2] 0x60bd86099e6d860c17b20c179cc383c59cc38394961c1d8c963838305ec8b30a31ee230267259339228cf92c042770774213b5762138a3084ed0d884e4ce1b084ed7442770774427099c0182f11f5a1b2857f43118305ec8133924ce5b1467c9070775c1c505184efe00a3112bc01887d09cd109c182f642cc3bb20c1788c099c364ce48a33e1b070715c1d56383800000004ce1261e166060b0951f,
n 51 6 [1,5,3,100,10,14] 0x161c909d4008ef1ee48043c02de0087923dc02de1a07aa010fb0e0087aa336f5872802dec6931802de548a6b8baa2cd65a8a016fb18043cc6061f94010f685399a46614ed482a3004ea08321ed00879a0c8784010f6ba1282eb450b2dbda4f65b0b4a2cb0ba82d971aa248ef858043c16247fc4010f0b163d4450b76268584166c41,
n 51 7 [1,5,3,4,100,2,10] 0x4c8f2a8d03d53bb0e3b5466deb0e3dd93b00b78ed9026aa6c392a808ef002ef6405de08ef1f97a590002ba2cd65a8a00b7c5e51600b79722805bec67663030fca76287a7cac693187a7d8ca48546009aa005dec80bbd76dc820eed3b341dc23b685399a46614ed49ae84a0bad162cb0ba82d971542c05d0f2430170bca247f7859d82c3ebf88ec2cb6f693d96c2d20b163d4450b76268584166c41,
n 51 7 [0,1,5,3,4,100,2,11] 0xca376fbf8f9fc15c8c0b91a4b6491a17486fa2ba8b14c6298ca134123db04d0526dcd28c382c8d0cbba18cffd04de434ada4bd2f5a1686acb548c0bd40d519b7a6a66e046fb13b42d55975,
n 51 7 [23,0,1,5,3,4,100,2] 0x65cf2e69ce1a4365cd5714c6298cadcc182682936e69461c12fe87943215fa3b7c8695b497a5eb42d0d5cf35035466de9a99b811bec4ed0b5565d44609c7f1e7dcdd7eb695b497a5eb42d082f2eb975,
n 51 6 [0,1,3,100,6,14] 0x685399a46614ed247b9249f6c49c91eedbfb340fb04ad8cf2b1a4c6192f632a4507ad7412b4500b7d8c9398c0c3f28938596ded27b2d85a51342c20b362144848f0b24e0b0c9fe224e162c7a88a16e95726bb6a9255db753411d782750402a7800064bc502aea82f2e2cb05d51,
n 51 7 [0,1,3,4,100,2,6] 0x1def1f6681f6080177b6c05de831eedb48cc53b429c6693400bbd0602ef02a7908fd2830057283d6ba094d002ef83000fc13de4dcb062805bec65ccf318187e521078a09ef2b1a4c609ef632931342c20b362085b6d0e0c86db0b8344850f0b120f82c32cf88569e165b7b49ecb6169058b1ea2285bb53411d782750400bbdb602ef41d5b60153ea1a07800153c26a920153c027bc502aea82f2e2cb05d51,
n 51 7 [0,1,5,3,100,2,14] 0x2c3802b8000bbd669b61802ef2b87bcac6931886bd8ca914e5e2f0d1672e5c31402df639b318187e54db429ccd2330a7692005dec30177d1908fdb860a63b66cd4c70a6dae84a0bad142cb6f693d96c2d20b21743c32190b85e1a24e5785cd82c831f8a6c2c58f51142dd89a161059b104ab921354909b37002ef6184c7e5f561961c000435e280ab8008be09d42a82f2e2cb05d51,
n 51 8 [0,1,5,3,4,100,2] 0x2ef642ce7bb2017788c02ef6185874377b0c0b31b000bbce6149e2ce6149cb49ca149d8e93a985272d272852763a4ec6293805debb0b3436faec3bded640117c3bded097a36933877bc212e0b0e4ac3853877bda482938aa4ee877bda2805de234367a1b280cf4311805dec82cc061f5981a9e00b32561cb62c38293baa4e28a4e000e7ea3341def0402ef642cd0d7ec805de23161c52700161cb3a8a4e2c382938aa4e2789c52700045f519a0ef7821363e1355e27960b0d62f,
n 51 7 [0,1,5,3,4,2,345] 0x76e00015e9b00bbc00057e53609df9b0000af458329e0002bf28b0bbfc5972292d8c6cc64b286c20367b44b9a70e1097000af64015ebb6e4d0d99a58cc36d4b35d094175a2c40f5f0b02bf82c037f8831de1602e8792180b85e416d37b1b3db4c2c6c162c7a88a16ec4d0b082cd883514ffcec093f00005784c76c800af3b25d46d5259d86c05dfc502aea9a1dc20ee6d42a82f2e2cb05d51,
n 51 7 [82,1,5,3,4,2,10] 0x991e551b552ec392d51b587000afca6c11de010f1b64a6b8baa2cd65a8a00b7c5e51600b7972292d8c6cc64b286c22e009aa0015ec802bd76dc9a1b334b1986da966ba1282eb458b2c2ea0b65c550b01743c90c05c2f20b69bd8d9eda616360b163d4450b76268584166c4100abb276016f1db23dc02de017785749d86c0ab8ecd0ee107734ec23b0583a3e2074782ced1]
def nb49 : Array Node := #[n 51 7 [82,0,1,3,4,2,6] 0x124f4b198db436334b34002be0dfdc0a9e49c6d06507ad74129a0015f06001f8207c9b960c525b18d98c9650dc4d0b082cd88216db438321b6c2e0c16d37b1b3db4c2c6c162c7a88a16ed4d0475e09d41000af6d802bd0756d802a78daa4b00a9e0103e2815754179716582ea8fd9ae1c270e6815c002bdb600af418f7db00bbc2ba79b86c0abb9b82c049f10093c17cdd10157,
n 51 8 [82,0,1,5,3,4,2] 0xaf6185879b618015ec8015e7307ef167307ee52583f7632587ee0057aec2cc66febb0927b59058725ac386c249ed2581fb8a7eee8493da28015e230ae86c85743118015ec82c386d61da62c381fbba7ee287ee0007dea334124f0400af642cc671ec8015e2305870dac392c58703f714fdc4f1387ee0008bea334124f0426bfc0aa7c4f2c1603e9e0057b215ddb88c2ba6bbd902cd203e9e04c0124f340117d4668249e0857e8e0b02a9f0ae02ff0580fa780a3,
n 51 7 [0,1,5,3,4,2,160,649] 0x16696492c90da6d25745458a8b15208e0801bc135f6e60cd49b734bd6c416882d1c97705a4d382d10b682e2d63b358ecd63b6b48da46c11be6b2b41dcd71067,
n 51 7 [0,1,5,3,4,160,14] 0x65d9c33b700277c00aec39b32e9b61809df2a43fcac793183dfd8cb914e5e2f0d1672e5c3141efe5639b3183dfd8ca9b6aeccf2335db72080d9edc334e1c2c36a6399cd8cd31db366ba1282eb450b0177bc9ec05c2f2890b85e182c85e2c3009df9b3d95bd85cd82c58f51142dd89a161059b104abb21335b21382ed6498f9de18ec3e3f6b61804efa6c26d6769b00f7f14055dacd0ee107735ac26b0589b7f04dad1,
n 51 7 [0,1,5,3,4,2,160,451] 0x5986e7b813be94da4a6315162a2c5319426826839833526dcd28c3c416882d1c97705a4d382d10b682e2537f35c67a8ecd63b6b49ac766b2b4216e171067,
n 51 7 [571,0,1,5,3,4,2] 0x15ec802bd8636c94e5e2f28b3972e4525b18d98c9650d80057b200af5db72686ccd2c661b6a59ae84a0bad142c05d0f2430170bc82da6f6367b69858d82c58f51142dd89a161059b106ac9de18ed9ab0cec9751b5496761b0144f140abaa6877083b9b50aa0bcb8b2c175440009ee0000af0ca7a2c7d9e2897340d9e0b87344b829f7f05a19bd1623782c4f5e8824fc760000af,
n 51 8 [0,1,5,3,4,2,160] 0xedc15d407e3609df48cba7ffd29ee09df1b19702a764a9d01bf36015384678b347002a764a9e33c58467292c233b192c467057a3084d7da12e9fef6d1b426be109702a764a9d76135f6b204ef86c26be664d99986c26bed24119c54677426bed14ae207af8570b015fcac2c037f0af1063bc0a9d92a70170a9c09df2d8577b24adecb604ef9208ceea338a2338001cf95859a09af8215388ce00054f667654ec854e04ef9226d61b136b2409df0d82338a8ce26d6233826be69170ee08987734135f0436abc15b7c560b07c0f,
n 51 8 [29,0,1,5,3,4,2,160] 0x5723c8099e02bd8726cd236b0e153e53767360153a2e33c580a9f28b8cf165c8a4b63498c9652405784e6d1b4284e153b2a9d76dc9a1b3348cc36d49ae84a0bad16257105705958582ba202e8792180b85e4165b7b49ecb6169058b1ea2285bb1342c20b36208a9c046735b259aa76454e09df25ac6cd648277c3623389b5919dacd08bd99ad613582c2b6f9582dad10054e0aeedc54e09df240af6648277c3609809af9a057b33405705856df2b0587c0f0467,
n 51 8 [165,0,1,5,3,4,2] 0x54e232a7618015388ca9ce6165ca4b0b2ec64b165c0a9c4654e06e149f688c21ef0d8527ccc92ccdb8527da482cb8ab2ee8527da281539cca9c46153843de5b0aef6495bd96c21ef24165dd5971459700053f2b0b34149f040a9c4654e3ce153843de489b586c4dac9087bc360b2e2acb89b58b2e0a4f9a45c3b82261dcd0527c109e3f09dbf1582c1517ca9ddbe4021ef243b7599210f786d65ddba980293e683b74ce683b7e8e0b076e02ff0583b70437bb7030545f,
n 51 7 [29,1,5,3,4,10,14] 0x161d909b58011de054e266b9bb0e9b35808ef2802dec7931802de5c8a6b8bc3459acb86283dfcac7366307bfb19536d5d99e466bb6e415180266b6a6399cd8cd31db366ba1282eb450b0177bc9ec05c2f2890b85b582c85e26b008ef9b3d95bd85cd82c58f51142dd89a161059b104abb276016f1db255c016f0437985be0023bd36b31f979da6c0ab8ecd0ee107734ec23b058da7e21b4f82ced1,
n 51 8 [29,1,5,3,4,2,10] 0x2cc4c6cd608ef4ac389a4d608ef1b58702a764a9caebf36015384678b3588ce054ec953802de119ca4b08cec64b119c45e8c2098f69ac2746d04c784d6054ec953aec131ed6408ef0d8263ccc9b3330d8263da482338a8cee8263da295c4ae20cd7e132b0b0af1358153b254e02e153811de5b0aef6495bd96c08ef24119dd4671446700039f2b0b34098f041580153802de54ec854e04779215c671e1bb3435f92047786c0980131e68570ee0d987734098f042b9d82c162bc560b0342f,
n 51 8 [29,0,1,5,3,4,2,10] 0x991e404cf098da561c2691b5870a9d909cd8153c590745c678b29071479e2f28b1e72e4525b1a4c64b292117004d09c2a76553aedb934366691986da935d094175a2c4ae20098181e1602e8792180b85e4165b7b49ecb6169058b1ea2285bb1342c20b3620802a702cc9130d899208ef0d804c8ce098f3422e098263c10cd7e162bc130685e086f03bbc054e3cea9d9004c3626480134b735c383666cb7040c9e0b0747c40e8f058193d10467,
n 51 8 [24,29,1,5,3,4,2] 0x2a711953b0c00a9c4654e730b2e525859763258b2e054e232a70370bd7b446116f86c2f5e6649666dc2f5ed24165c5597742f5ed140a9ce654e230a9c22df2d8577b24adecb6116f920b2eeacb8a2cb80029f95859a0bd782054e232a7b33b0a9c22df25661b5992116f86c09802f5e68570ee0accd05ebc10ae760b0824f1582c1593ca9ecf20116f9226d61b136b2422df0d82cb8ab2e26d62cb82f5e6917022f822746682f5e089b582c2093c4c0f3e0b0564f0a9c00597,
n 51 8 [29,0,1,5,69,3,4,2] 0x4b0e6f29b61a5929ce2f28b39972292d8d2632594954e232b64ac46a9d9b0e5ba3242bb0e48d8e8bd8e290745b5764272b5db72686c03a401c36d49ae909f63ba00a5c2c4621f210e230b645192158592363bbb1c50000297056232b65ac465e5f25ac6cd649797c36363d9b59b1dac4dac02b01e7c42700784e6b58073582c02b087056232b670b88c5186e8c9ece1b6ef66a60eb00ac079f109c01e139a25c01c2e5e0b0a678870533c16172f08706c7,
n 51 7 [0,1,5,3,720,4,2] 0x25860a97cad86015b256231eec8bebda6061f2415bed31b3792539c5e516732e450677958d2630677f9952e920be51b178a41878056c95aedb93429ccd2330a76a4d09e3ccc4b8cc311f689735d094175a28588cad9159770bc82cb6f693d96c2d20b0c63defa39ec0d4f0be8e0b15efa7b142dd7b342c20b35ec16b64ec8c76cb588cec96bd3359277a63b0bd3dadbe1e6b147bced3dfe3b55b594d6ab3b15acd0ee107735ac26b0580567b,
n 51 7 [29,190,1,5,3,4,2] 0x4b0c404f84c73a592802df17945802de5c8a4b63498c96009b226bb6e4d0a73348cc29da935d16e50b775a2813644c461790596ded27b2d85a4162c9f526285bb266858b7059b2616ed62313644c46d6ca057da6d6935b4cc3fe490715afa6b1483bad63309a8c66d6d35bd999de0b6cf79edac1659d93b231db259c461013ed36ca792004c76687716e0ee69d8b71d82c13c986c7e0b3b498983d5e766b]
def nb50 : Array Node := #[n 51 8 [29,0,1,5,3,4,43,2] 0x2a71195b2562354ecadb0cb0e56c305686eb6026794e7179459ccb9763bf4a41c58ee5e883963b958d6cc71dc238056c95aedb9068c2015a13b5a666b63369b56cd742505d68af6232b64ac46f6c802c395bd961c477e9ec523b8003de15bd820ac4656c82b1340df805603cf8b0fa66b2d961c477136b23b8008bf466b58225d3c02b3d82b1195b20aecd2e5e01580f3e2c3b4ec396ccbb4c04cd5cd4ce126735ab820adfb3056f80567b0477,
n 51 7 [658,0,1,5,3,4,2] 0x12c39bca6d86964a738bca2ce65c8a4b63498c96524057642baedb934366691986da935d094175a28588c2bb20ae5dc2f20b2dbda4f65b0b482c57be9ec50b75ecd0b082cd002b88c2bb206460325ac6cd64818d80ca6d653594c0c56b340c20335ac26b0581bd80c16d67b1eec85739857647b9cc6cde4826bc360d4f245f5e1b1e4f8a0c0f7416be28c03dd12e689e3c1188f9a25c1274782c099ef664c782c0c3e7b2a4780c0c3ed64eef80c099e6b,
n 51 8 [30,29,0,1,5,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b29202bb215d76dc9a1b3348cc36d49ae84a0bad15ec4615d90ae237b645872b7b2c3886fd3d8a43700123e8cd002b88c2bb2d623161c6cd64961c437136b21b8008bf466b5823097c688f958995bbdacf69dd90ae230aeca77118b0e1bb0e49970d809a2b9a99c24ce68057030f826bcf60ae09af030f9ec10dd5388c2bb215c46a9d90ac086eec371483bb09cd52e1297361382161c04cf0ae04cf0607b58181e15c181e015c099e15c061f05770b78133c061f,
n 51 5 [1,659,3,118,4,2] 0x1b7c8259e063b019b73437cb91ae29b70057ca38a06dcc19aa9a00e69461c2f25dc166df4c2c19c0c16b1ca16d058b7,
n 51 5 [1,5,3,118,4,660] 0x26acdc0eb960366fa6065ae27159b802be51c5036d60cd199a00e69461c2ea5dc16cdf4c2c19c0c16b1ca16d058b7,
n 51 6 [661,1,5,3,118,4,2] 0x337c8259e063b01b37d3032e46b8acdc015f28e281b730668ccd00734a30e1792ee0b66fa6160ce060b58e50b682c5bd728eefaa5503cb54b89d56a5dbd52370b,
n 51 6 [474,1,5,3,118,4,2] 0x4e50ba40c760348527e5c8d7152f328e281b73066a46dc0c01cd28c385e4bb82d234e0ce060b58e50b682c5bd725747b375459d535aad33542c0f6f,
n 51 7 [0,1,5,3,118,4,2] 0x490bcde53642e964489e2302bfb2059f1193cbd932ed311bf9769997240923f28b07178d72e4525b1a4c64b2a5d225bca39cf1481ffe866be0491ec8923d76dc9a1b3348cc36d2423712e00ea3689735d094175a28588d0f2431185e4165b02b8561690581ebe87d1c8601bf85ba380717ba0e2f142fa43342c20b350c10248f118923d9a88d293e4d46d5252efe1b0038bc0b3aaab6b29ad5752aa6985bc1452f9b50400237,
n 51 8 [29,0,1,5,3,4,2,11] 0x15e48c04cf02b805761c92179b234d90ba447d78fd290715e397a20e15391a2de3c5948c525b1a4c64b29205700ad09c2a711aa70376919a1b3348cc36d49ae84a0bad1401538ad0c54e865b02b856864878eebc7150fa4334438421cd4305ac4dac02b01e7c2a711aa70176b11988bc96b1b3592622f0d878e26d63c76b3485de09323cd6b044a8780ac02ba537c02b01e7c2a711aa70171ee2392e4815d019e4c970d809a6b9a036f050afe6805702cf80564303c7,
n 51 8 [23,29,0,1,5,3,4,2] 0x25873794db0d2c94e7179459ccb91496c693192ca4854ecaa75db72686ccd2330db526ba1282eb451538ad0c54e865b02b8568648d2eee97150fa4334438421cd43042a739aa765ace65f8f25ac6cd6497e3c3634b89b581d60f59ad608965f00ac861539cd53b23dce78dc902ba1b3c9c6e1b0130013cd029783d66805702bf80564300564604cfcac396c0ae15d8724697774b8a41dd84e6a97094b9b09c102a70ac181e6b0ac099e6b0ac2b80afe158133c057f,
n 51 7 [662,0,1,3,4,2,6] 0xfe5e9198d843633482046ff06feff649d283283d3374128cc08dfe0c003f01079372c18a4b63498c96526200e16105803c410b6da1c190db617060b2dbda4f65b0b482c58f51142ddab8c1f6008dfdb6237f41d5b66f9f26a36a926f9f0dd4a6d653594ea554179716582ea88447c2bb79b843dd0625f6c25d063ddb681c29c0aff614e81c907ff857abe6e5737058093e2012782f9ba2953f0ae07cdd5,
n 51 7 [0,1,3,223,4,2,6] 0x15ff0fb48d9afb36e9340447e0dfdfec93a50600576d897830976d8f7418fb27ec3681c9280efcbd6ba03bfe94d0111f83000fc077e4dcb06292d8d2632595228997fd11dfba0dbf942b2f89a1b0782cd885745b68706436d85c182cb6f693d96c2d20b0363d0c76de432567c2c111e0b163d4450b76a681f645ea0223edb088fa0eadb4ab79351b54900003eca6b29d4aa82f2e2cb05d51,
n 51 7 [29,0,1,3,223,4,2,6] 0x32969b7260c49c1db83db831b48da4ae8b064dc5484715d2b416890c16934e0b2182d10b691769af6e0dad23691b6b38e183f6b046fb5942e2160aed0af07b707b691b48d8305e530b885c55,
n 51 7 [29,0,1,3,4,6,14] 0x1a833384e3341b509c54e3ec6649da24e3300a9e50837958e0cc6008f632c18a0f5ae82568a008f2b1927318023d8ca24e16db7b833db6c2e0d1342c20b3620802a79273d95bd85927058b1ea2285ba55d06d7b66b419576db59a08ebc136b040153c49c26d60153c004780abb582c4cc7826d689574181a3f6c068f419576dfd9a07d8200a9e24eb3211fa0712702ae080782c2c5f1058bc16100f440008f,
n 51 8 [29,0,1,3,4,2,6] 0x109fed23302a78d9bf6363302a7a4d02a741953948fc93854e71ca081c7e820e38153a0ca9ce3937038e52581c76325838e571343a72b0b342bc4102a741953b6c2a70153cb615dec92b7b2d80a9e480e3ba38e2838e26d66bec17d9a45dac102a76d953a0c2a70153c9136b0d89b59202a786c071c4dac1c7099ff04a1f1582c09f3d299e999f342bb8705f6685728ef82054edb2a741854e02a79215c66fe1bb3436f9202a786c009857e6e0b04a1f1582c09f3c01c7,
n 51 7 [0,1,5,3,223,4,2] 0x111fca6e8e83a59122781b897c84b81b93cbd91464d186ccb920223f94580efc6b972292d8d263259522919dfd450fba1007942b2f6aec0aff8447d76dc9a1b02bfea336ed49a15ff6815ff0088f9ae815ff01dfbad142c05d0f2430170bc82cb6f693d96c2d20b0363d0cc33e4310ebc2c111e0b163d4450b7406c1e0b340aff8088f81b8447d9a81bfd9351b549fb0d80077e07d94daca6b29d45015ff22e91c2bfe682bfea82f2e2cb05d51]
def nb51 : Array Node := #[n 51 8 [29,0,1,5,3,4,2,6] 0x213851a46d61d463695870a9eed374741d2bb29c72f483ba71fa51070a9eed1671eab96ec525b1a4c64b29200a9c109c0a9e1b213d186c84e0e38a71dd213c4ae216a5c16561712970b03743bb2181b85dd82cb6f693d96c2d20b163d4450b741d382cac2c84ed626d60519176b0a9c0dd53aedac0dc0a9e4b58d9ac902a786c1c7136b0e3909c14684e6b0584a1f2b05b5a34766a01f05196615381baa75d8f70371461ba3250386c130427051909f9b82c049f10093c17cdd101c7,
n 51 8 [33,29,0,1,3,4,2] 0x153b254ec3002a764a9ce60000f292c0001ec64b0000f02a764a9c46153849de5b0aef6495bd96c24ef240000f74000f140003c0a9c4654ec854e12779226d61b136b2424ef0d80001e26d60001e1b1be1135e2b05844df815388ca9d90a9c24ef25661b5992127786c009857128f82c226bc560b089bf0000f02a784f06109da1b084e661b084ed7421385d084e1058427682c213861384213b613b4213861384213b613b4427,
n 51 7 [29,96,1,5,3,4,2] 0x961cde536c34b251e78bca2c79cb91496c693192ca48187fb230ff5db72685399a46614ed49ae8b7285bbad142c05d0f2430170bc82cb6f693d96c2d20b1433f419c50b74339a162dc1668670b70537f6461fec36b6502be9b6b49ad3661ff248398daca6b3190715ac662aea319b5b4d67b157159edac16061fe3ce537f640c79c3667c96982f24055c599a062dc066d985b93efc160619c060b2ccab815de066b,
n 51 8 [29,0,1,5,3,4,2,14] 0x161c002a705872f772b190731f7763290714e5e2f0d1672e5c317bb958e6cc7ddd8c01384e33a3336a13854ec354f46523f6e19a98e6736334c76cd9ae84a0bad14098573d95bd802786432170b618b0f367b2b7b0b9b058b1ea2285bb1342c20b362084d1b3e136b09b5966153b0c26575f6b618b0e9b09b5961ceee02ae0022f826d613582c575f826d688130ae9ef673dc01361aa7b3406f8f7618b0e9b59a1bbccba6c0abb739a99c24ce6ee70432de0b0fcfc41f9f05865bd10777,
n 51 9 [29,0,1,5,3,4,2] 0x54ec3b0f36ca203e6d8654ec9539cc083c59cc0839496041d8c96083953aee13a1ebd931afa0f7d7709dacac386e13999366661b84ed24041c51077613b452a711a29bd0d9369fa188ca9d95872da283dec92fb7bd96d61c901077441c5041c029744ef859a84e0953b3665dbf11a263d075ec95388d61c9b36b0dd9b592b0e1b01071a37b5820e84e6d99777c1b32ddf9a84e080607803cfa083d1b1e0b004cf2a766cca0de234c0fa5ffd92a711ac39366530f0dd9a5ebc95870d8838d1bd4c109cdb34ce0d9b373cd427052f3fd1c1600f3ed3bf017f82c0133c0107,
n 51 7 [8,0,1,5,3,15,17,2] 0x3647911e48f3a637a6365cb98a532badcc182684ccd199461e39234527105962c5da16c6a479a801fd565aa5532b42d0c9c64e2923ca4155e496c92a995a16864e3271337,
n 51 7 [8,9,0,1,5,3,17,2] 0x1b23c8df7235dd55f5b98304d0b416c72468a4e3c5e3d685b1a91e6a003fd5f6afad0b4327193891e48f3a637a6362b42d082f2eb975491e520237d5f6afad0b43271938b3724b69,
n 51 8 [8,0,1,5,3,17,2] 0x1d0f64262309b20e8788c1d0f398d63e2d9099cc1d0f64598004c360136426bb276fb59099c00269b0d63dd0b30ba4edf68a013642623009b4c00261b0d63c5172fc5d151fc450d63dd05982b3344edf041d0f64262309b20e8788c01970136b1404ea2804ce02750413c7c383bc04ea883a1ec84c4613641d0f118032e026962809a450099c04d20809ada20269440197,
n 51 6 [1,5,69,3,17,10,14] 0x9a99b86d05c061ce54f98a5314a655b4ada72eb9750c878043c321e010f2c5962da914ed00e6d4321e68043da5187042d2b617960baa24bc16010f0be942d1685a27,
n 51 7 [1,5,69,3,4,17,2,10] 0x8c0752187e4ed05ea93374e46bde90d94a62e46b8a53152f3cbae5d40be40be43b9d8773b5b4ada4b1658b00e6d5b9bb687734eda914e69461c1cb05d42f205c2c4382cec2d2b60be942d1685a27,
n 51 6 [12,1,5,3,17,10,14] 0x26a66e1b41701873953e6294c529942936e0b8c17187a0942d2b617960baa24bc16010f0be942d2b85856d2b69cbae5d5c38955e010f2f4bd351,
n 51 7 [12,1,5,3,4,17,2,10] 0x2301d4861f93b417aa4cdd39198fa4365298b91ae294c54bcc2e3073060b8c148dbf412e582ea17902e1621c16761695b05f4a1695c2c3975cba817c817cb87154fced6d2b692f4bd351,
n 51 6 [1,5,3,15,17,10,14] 0x4d4cdc3682e030e75b4ada72eb97504e010f2ce010f2a52c5298a532bad49b704d04d0999a3328c3c52b68a4d149c41658b17685b1,
n 51 7 [1,5,3,15,4,17,2,10] 0x8c0752873b417aa4cdd391a5fa437975cba817c817c8273b2ce76b695b494a62e4f38a5315296574268398304d05236e6668cca30f149a3902e8a4d14adc41658b17685b1,
n 51 6 [9,1,5,3,17,10,14] 0x26a66e1b41701873f53e6eaadd55f5a936e09a09a1682d8a56d149a2938f178f5a16c56d2b69cbae5d4ac4aaf00878ad0b420b,
n 51 7 [9,1,5,3,4,17,2,10] 0x8c0753273b417aa4cdd391b77a437d55bb91aeeaadd4bcc268398304d0526dcd05b149a3902e8a4d14adc78bc7ad0b63975cba817c817c958aa7e76b695b48ad0b420b]
def nb52 : Array Node := #[n 51 6 [1,5,3,54,17,10,14] 0x1353370da0b80c39c53a453a5aead750c878043c321e010fea52dd55baabe8a148a705c60b8c26f4261c2d269d105a20b2182c86885c4171,
n 51 7 [1,5,3,54,4,17,2,10] 0x4603a90c3f27682f5499ba72368f486daead75bbcdde43b9d8773b14e914e9eaaddc9e77556ea52fa285c60e6ec17182914e137a130f105a392ee882d149a72182c86885c4171,
n 51 6 [90,1,5,3,10,14] 0x587242750023bca4b143fa4287f2595229ac50ff50a1fcd6555a14e66919853b520a8c01355ae84a0bad142cb6f693d96c2d28b2c2ea0b65c550b163d4450b76268584166c41136f92010f4b0043c9039792c10dea8043dac010f55539ac0ab8021e68643c20c879a010f08021e0b04e89f7058043d1,
n 51 7 [90,1,5,3,4,2,10] 0x991e551355361c95404778016fb202df047795e7d2c94d7175459acb514016f8bca2c016f2e452581e9f047792ca48546009aa005bec80b7d76dc9a14e66919853b526ba1282eb458b2c2ea0b65c550b01743c90c05c2f20b2dbda4f65b0b482c58f51142dd89a161059b10410dea9db58ed554e6b1eec9d805bc76c8f7005bcec9005792c05de49d92c0ab8ecd0ee107734ec23b0582744fb82ced1,
n 51 7 [1,5,3,17,10,14] 0x1eb827500f5c2b704c6c002b7000f5c02648a79e4b0099ac0026a84caf3e500098021e0132453cf0a7009d1840026a870e00130043c422f747a9e1146d1e1747a9ed1402648a79e5b009b2c0026a84cae200130043c422f146ddf174697f114422f743d4f34663e1608d7bc2cd0f53c1,
n 51 8 [1,5,3,4,17,2,10] 0x132300adc3d7000adc133b2b7642b709aa0f5d2a87ae056ec95bbd72a4f856e098d86a2f84cd60013540add92b71e700999a7ca00131d81eb927ae4b009d1840026a815bb256ebb12a7b590e1c00263b03d724f5c29c4a9ed241e9f744a9e11492de1744a9ed1426cb0009aa056ec95b80b804cae200131d81eb927ae5b0f5c1e9f14a69f17494bf1141e9f74254f34a9fe1609567c2cd0953c1,
n 51 7 [24,1,5,3,15,4,17,2] 0x16fc764692304b3c364786478609cecb39dada56d25237314a62a52caeb48f6c134148db999a3328c3c5cc8d149a295b882cb162ed0b62c80d35337ab2d52a995a16864e3271,
n 51 7 [24,9,1,5,3,4,17,2] 0x5bf1d91a48c12cf0df48eabbaab752f3691ed82682936e682d8b991a293452b71e2f1eb42d891b991b99593e5e76b695b48ad0b420b64069a99bd5f6afad0b432719355975,
n 51 8 [24,1,5,3,4,17,2] 0x15b88cadd860056e232b761856e098d8015b88cadce615b8b300098ec1a9c96a7258cd3ca4815b88cadc0dc5bbed11803ef8004c760d4e4b538538b77da48669ee85985d16efb4502b73995b88c02657100098ec1a9c96a72d8d4e19a78a57ff8ba566f88a19a7ba0b30566685bbe082790926f04c0c06a704ea15b8d4e026d62809d450b77cd007df013a82027968809d51,
n 51 7 [187,0,1,5,3,4,17,2] 0x65cf2e69ce1a4365c8d714a62a5e6dcbed969e68013da914e69461c2c8616860b21a56c17d285b42c89eae79a80d3566ea65532b403b5565d48c1f0f9ef75c07df4ada4b1658b05a485f442d0f2eb975,
n 51 7 [0,1,5,69,3,17,2,14] 0x190da4591f87361ce54f98a8b14a655b4ada50be1a17c398f3731e6cb1658b6a4539b8746d98e6cdb4a30e085a56c1610e1621c1610fd285a2d0b44e9a99b8259e35efa80d4caa6ab2d500ed55975,
n 51 7 [0,1,5,69,3,4,2,131] 0x46364e439ca5317235c54bcc13a7bf5817c817cada56d258b2c5d19a25db9bb35229cd28c382560b0de785e40b82d2b60be942d1685a2703547754d4cdd4caa6ab2d500ed55975,
n 51 8 [0,1,5,69,3,4,17,2] 0x185d92cc791ece1711a5867672a8fb0c2cc6d20b9794e7179459ccb9168caa7b1ca746a65d8e292d8d2632594956e233bafb251ab764188f89d184c5699e8d338ece4f672d99726938b468ba31693a2dabb32b946d640623e6e576995da14e01d200e14ed49ae995d4661da2800e7e162310f90871185b221c56161bcf058ac438379e3b393d9cb6051bb46285ba0000e7e657ab2599567d9a88c03b3acea767a94daca6b29d4aa84f2c387ecb09d41c3f195c01f2b9b500ea82f2c43b2c175087,
n 51 7 [0,1,5,3,4,17,2,147] 0x64309f03ef894bc3e1e05c8c0b91a4b6491a17486fa2ba8b14a62a5e61242fb4123fb05c60a46dfa0942c860b2185a182c8695b05f4a1695c161ab2d52302f501a6acdd4caa65e30f1842d975,
n 51 7 [12,0,1,5,3,17,2,14] 0xc86d22c8fc39b0e72a7cc5458a5328526dc1c3a305c61e8250b4ad82c21c2c4382c21fa50b4ae1614d4cdc12cf198fd406a65532f1878c216cbaada56d285f0d0be1a670ccfe6cbd2f4d472eb975,
n 51 6 [0,1,5,429,3,4,2] 0x4e439cb91ae2a5e7923c91a56d2b7565ab2873060a46dfa51876b8c21792305a56c16885c416882e351dd5353375328a381aacb0f1842e2171]
def nb53 : Array Node := #[n 51 7 [12,0,1,5,3,4,2,131] 0x8c6c9c87394a62e46b8a97985c60e60c148dbf4129582c24de17902e0b4ad82fa50b4ae16103547754d4cdd4caa65e30f1842d9754c5f84a5e126f02f902f95b4ada4bd2f4d472eb975,
n 51 8 [12,0,1,5,3,4,17,2] 0x2d3b2598e2bd9b4e234b0cd0e527f618598da4116f29ce2f28b39972281cfcaa60b7f2981cfd4ca0b7f1496c693192ca4857665728c39072b878c4bb8f2bf1844b8214e6691985384933742505d33142c4621f210e230b6443958870b093782cac2c43824de34393a1cb61648039fba073f140001cfeac96654ff66a2300d0eb3a9a1ea536b29aca7514657072bb8ea154179621d960ba843ab7118073f37f788d5bb299c0e7e99c0bbe126f0177c0e7e05df4ce09378d0e4e872d99726938a073f740e7e2d27772b81cfda032b81bbecb02efd405df658377d5,
n 51 7 [9,0,1,5,15,4,17,2] 0xc91e48d39c3486fb91aeeaadd4bcdb98304d05236fd34ce392345268a56e2e2ed0b63523cd4069ab37abed5f5a16864e32712e48c5298a95b281bbe30ed2b1714a65,
n 51 6 [0,5,15,4,17,11,16] 0x5898ba9954cb271938a496496e21b745dc161afedc26f6e95b4b4a30e134134148db999a66a65532c9c64e2034d59bd596a85a1,
n 51 7 [0,5,3,15,4,17,2,11] 0x1949c64e205c8c0b91a4b6491a17486c1712b743177430990d2b69894c5ca46356f14a62a52cae84d8b48f6c134148db999a3328c3c9c64d52302f501a6acdeacb54aa65685a1,
n 51 7 [23,0,5,3,15,4,17,2] 0x32e79734e70d21b04bf90f2861321a56d25c8583c5298a94b2badcc18268291b73334665187ab9e6a034d59bd596a954cad0b42468a4d14adc4165898bb42d45271,
n 51 6 [0,1,15,4,17,6,16] 0x694c394caa65685a1492c968db86dd2c1b4cda664dc2626e95b496262ed0b5149a295b882d4caa65685a101a6acdeacb563271,
n 51 6 [0,1,3,15,17,6,14] 0xd48db86d3b6d0b42b695b4b4cda6609c9396724e54a58ad30e294caec52b6885a8a4e20b2c58ba6a66ed0b4206ab2d52a9964e3271,
n 51 7 [0,1,3,15,4,17,2,6] 0xc9a16860f6e0f6d2d36e4c18e47d21b699b4cf6e0f6e0c1384d6695b495a61c5831d7f8a5315296575a16a307b68a4d14adc41658b17685aaedc1d4069ab37ab2d52a9964e3271,
n 51 7 [33,0,1,3,15,4,17,2] 0x1923c91a738690d91e48f209c26b34ada4b97314a62a52caec72468a4d14adc41658b17a91e6a034d59bd596a954cb271938c18268291b7333466518709a09a1,
n 51 7 [0,1,5,15,4,17,2,16] 0x32532a994f3b99e773492c97372e90dba52b78b0d78b09a2d2b69694c39ae63aff04d05236e6669996262e0b078d5bd149a295b882da16c54caa6ab99e7a80d3566f565aa16864e3271,
n 51 7 [0,1,5,3,4,17,2,143] 0xc84cedecc0b9181723496c92342e90df45231ae294c54a594ccd1991ed82682936e69461c2d121a293452b712c4c5da16c6acb548c0bd4069ab37532a995a16864e3271,
n 51 6 [191,189,0,1,5,3,4] 0x2a52cad49b734a30f14adc4b1317685b14d4cdd4caa65685a1938c9c436964aa65685a1938c9c40753b5b4ada5d288ccda660b8a1e5d72c47976f9,
n 51 7 [191,0,1,5,3,4,17,2] 0xc96bbf2a1d39c3486ca8b14a62a52cadcc182682936e69461e24345268a56e25898bb42d8d70f3501a6acdd4caa65685a1938c9c44609e7b96759a56d2e962da66d3305c50f2eb975,
n 51 7 [0,1,5,3,15,17,2,14] 0x643692879b0e75b4ada50be1a17c304f3659e6ca94b170dcb8a532bad49b7370c723e09a133346651878a56d1c342e8a4e20b2c58bb42d8a6a66e09678d2fea06ab2d52a995a16864e3271,
n 51 7 [0,1,5,3,15,4,2,131] 0x118d9390e704e9efd605f205f2b695b494a62e4f38a94b2ba1341cc19a91b733346651878a4d1c817452b7105962c5da16c40d51dd535337ab2d52a995a16864e3271]
def nb54 : Array Node := #[n 51 7 [189,0,1,5,3,15,4,2] 0x4a6c465aef2356eb695b4948dcc54a595d691ed9a91b733346651878b991a295b882cb162ed0b6351dd535337ab2d52a995a16864e3271643699b1376e59ecd4caa65685a1938c9c40753b,
n 51 8 [0,1,5,3,15,4,17,2] 0x28764e43e231b5fb2a1c469619e9c9fbec34b22a3f3f748155eadc4671af646e5e2356ecd98ac4fac262bb3758f4e4fa72d99724a732939417ce65c8b49caa641ca749d4ca41c525b1a4c64b29230afa4fd281bbed5d941fd9245faedac801c7cda36859dda14e66919853b490039f9b46d33657686384a0863b45888ca1bec9447c471ca22b930d77a4c5710d77a25b7b49ecb71240149c615f1293800e7f466c41ab2566f119297d9a88c01e9c547f53d3d427961c3f6584ea1c3f54a6d653594ea2800e3f466d42aa4f2e2cb49d51,
n 51 7 [0,1,5,3,4,17,2,98] 0x64309f1582b9181723496c92342e90df516ea2dd55ba97984d048f6c134149b734168590d121a293452b71e2e8f5a16c6acb548c0bd4069ab37abed5f5a16864e3271,
n 51 7 [135,0,1,5,3,4,17,2] 0x32e79734e70d21bee46bbaab752f36e60c134149b73416c4868a4d14adc78ba3d685b1ab9e6a034d59bd5f6afad0b4327193888cac05df171fada56d22b42d082f2eb975,
n 51 7 [9,0,5,3,4,17,2,11] 0x1949c64e205c8c0b91a4b6491a17486dc5e2e91fb77556ea5e61362d23db04d0526dcd05b27193548c0bd4069ab37abed5f5a16841646862ee86392790d2b6915a16872eb975,
n 51 7 [23,9,0,5,3,4,17,2] 0x65cf2e69ce1a437dc8d77556ea5e6dcc182682936e682dab9e6a034d59bd5f6afad0b42097f21e50c5d0f21a56d22b42d0e5d72ea468a4d14adc78ba3d685a8a4e20b56f1,
n 51 6 [9,0,1,3,17,6,14] 0x6a46dc369db685a1ea5e61685bd55f6295b442d45271e2f1ea6a66ed0b4203abed5f64e32715b4ada5a1684ac2eef24e282f2eb975,
n 51 7 [9,0,1,3,4,17,2,6] 0x32685a183db83db4b4db930634ef486c2d0b7b064ddd55ba979b42d460f6d149a295b8f178f5a16abb707501a6acdeafb57d938c9c5a16876e0f6e0cac308f131fada56d2282f2eb975,
n 51 7 [33,9,0,1,3,4,17,2] 0xc91e48d39c3486fb91aeeaadd4bce392345268a56e3c5e3da91e6a034d59bd5f6afb27193891e48f256455f994fd6d2b691417975cbac182682936e682d09a09a09a1,
n 51 7 [9,0,1,5,3,17,2,14] 0x643693279b0e7ea7cdd45baabeb526dcdc31a7782685a0b6295b470d0ba2938f178f5a16c53533704b3c6ddf501d5f6afad0b43271938ada56d285f0d0be1958667f362b42d082f2eb975,
n 51 7 [9,0,1,5,3,4,2,131] 0x46364e439faab77235dd4bcc26839833526dcd05b149a3902e8a56e3c5e3d685b103547754d4cdeafb57d685a1938c9c4ac252f03a7817c817cada56d22b42d082f2eb975,
n 51 7 [189,9,0,1,5,3,4,2] 0x129b4f48eabba979b48f6cd49b73416c5cc8d14adc78bc7ad0b6351dd535337abed5f5a16864e3271237323735b4ada45685a105e5d72eac86d33757dabeb42d0c9c64e203a9d9653c562e3f,
n 51 8 [9,0,1,5,3,4,17,2] 0x64ec9c9fc463a8f659388d2c32db946bd869645cbe7ee9011bfa738bca2ce7dcbb49fb5641d5749eafa41dd25949edb92fa4b576473f64a53ebb6b20041f368da1537685399a46614ed49ae862c175a8b888ca57ec94b3c471ca22b9303a7a4c57103a7a25b7b49ecb71245271857c4a4e0039fd19b106ac95ffc46534f66a23005b7172fd4b6f555b5f4d6ababa0020fd19b50aa93cb8b2d275455b88c6f9ec9c67c46add9b3158177c0e9e02ef8aecc074f16dc9b6e5b32e4d271857941bbee800e7f466e570429381bbecb02efd405df658377d5,
n 51 8 [744,0,1,5,3,4,2] 0xc9fb0c02ebc56c3064fd9064fce6220f8b642b1ae0c9fb2005d79205d792c0056c8ad761f8f6b2005d79205d785387e3da48441ee87e3c228add0fc7b45064fc462b642b43064fd9002ebc902ebcb60175e11078a15c42b88441ee815887040ae2080ac462b64193f1180175ed302ebc900baf0158a26d6530883c500289f1303341f8f0423ebc000c63c193f64562315b20c9f88c02ebc000c63c220f558ac515aac220f141f8f71815a677183f1e681300dacf0000baf,
n 51 7 [23,0,1,5,3,4,17,11] 0x65cf2e692da437d15d298a97984d04d0526dcd28c3825fc861321a56d25e97ad0b43565d4069ab37532a995a16aacba8377c4602e234ada4bd2f5a16845df2eb975,
n 51 7 [90,0,1,5,3,4,2,11] 0xca4b6491a174f4575162a52ca134123db3526dcd28c382c8d0cbbada56d25e97ad0b43565aa4605ea9a99b8237cd65685aab2ea8dddb9f70572302e461b4a594da1685321e867dd0c0756b]
def nb55 : Array Node := #[n 51 7 [0,1,5,3,4,17,11,16] 0x648e938172302e4679dccf3b9a496496d21b15ce2c35e2c268b4a5a5a0b42682682936e682d23431770b2184c8695b4bdb8d5bc861686a6b5597501a6acdea6b542d55975,
n 51 7 [93,0,1,5,3,4,17,2] 0x2e4605c8d24685d21be91b9baab752f3691ed82682936e682d890d149a295b8f1747ad0b6352302f501a6acdeafb57d685a1938c9c5923732b098575b4ada45685a105a1c72eb975,
n 51 8 [0,1,5,3,4,17,2,11] 0x60deadf20132b132b04c2bacc2b711ab70171ee234c974ad9972dc975b48cb856e2356e42e91184c6d202cff4b75fd2d27146e5e5ea93856e468b1f37c5948c539579401378e292d8d263259490d185b95cda368595c2b711ab7037688c01b780269aed0a73348cc29da935d094175a28015b8c1bd0c56e862b004c107f125c992e5b43490c52967ba511f150fa4334438421cd430413cb070fc13a8387e15b88d5b80bd4460125c27524bd4a6d653594ea28006de09d410e49f964304ea43,
n 51 7 [0,1,5,3,238,4,17,2] 0x32e79734e70d21b73c88c13a7c3c72deb34ada4b97314a62a52caeb730609a0a46dcccd199461e24345268a56e216890e262ed0b63573cd4069ab37ab2d52a995a16864e3271,
n 51 7 [23,90,0,1,5,3,4,2] 0x1391d72e6ab8a94b2b73066a4db9a518704bfa1e56d2b692f4bd685a1ab9e6a9a99b8237cd65685aab2eb973cb986d29653685a16367a19f74301d5ac46b695b497a5eb42d082f2eb97504e72df3ee2e3f,
n 51 8 [23,0,1,5,3,4,17,2] 0x56e7356ec80add956ec34b2131b480afe539c5e516732e45425f94013d2e292d8d263259490add956ebb6b2014bc0130013da14e66919853b526ba1282eb450adc60de862b74315802607678c6e4e372da1a486294afdd286f8a87d219a21c210e6a18215b9cd5bb35398063709d4c6f529b594d653a8a002978275042e87e590c13a90d5b8c1bc8c098ac01303b3c637271b96ccb9349c51be7ba5a0f1693bb95cd039f83466e570415b81bbecb02efd405df658377d5,
n 51 6 [0,1,5,3,17,182,2] 0x4e41ba74c8f3a61b4f47ee435ca18eeaafa1ca0cd36e0b8c3d08c3bde45dc1634fa6f66ce31fa31fa01c244f523cd53533701d5f6afbc61e355975,
n 51 7 [0,83,1,5,3,4,17,2] 0x32479234e70d21bee46bbaab752f30e60c1718291b7e8461c8f22ee8615cac8691a718fd18e430913837c837c8a27c05df1dbf99749cbbd228c7eb549c20ba91e6a034d59bd5f6afbc61e35596a8377c0bbf5,
n 51 7 [99,0,1,5,3,4,17,2] 0x648f2469ce1a437d45baab75297d0e7ec17182914e1e8461c2f25dd105a2934e0b442e20b8d48f3501a6acdeafb57de30f1842e2171bb07c3e7bdd701f7d229d22f62cd09217c2d0c2d0daead75,
n 51 7 [0,1,5,3,54,17,2,14] 0x321b48b23f0e6c39c53a453a5cbe1b97c398f3731e6fa94b7521dd55f450a4538387460b8c26f4261c2d269c16434416430590d10b882e29a99b8259e368fa81aa6b57b57de30f1842e2171,
n 51 7 [0,1,5,3,54,4,2,131] 0x231b2721ce006f4f7ebbbcdde453a453a7aab77279dd4a5f450b8c1cdd82914e137a130f105a392ee0b49a72182c86885c417103547754d4cdea6b57b57de30f1842e2171,
n 51 8 [0,1,5,3,54,4,17,2] 0xdaec966394f676b88d2c30005e3fcf618598da41c1f56ebb44cfb251ab76400ff89d184c00de2699e8d338001792002f0a732e4f4e721f290e73ee5da4fdab20eaba4f57d20ee92ca4e002f25f4906570aeccae518720e570f189771e57e308970429d83a4c1c29c248052706570b11a1e486230bca25710b137782cac2e213778596ded27b2d859201cfc0a3381f90c31e3d4431c2dd32b81460d592cc92decd44600002f59d40017d426d699cd613aa675556d7d35aaeae8cae0e5771d42a82f2e2cb05d51,
n 51 6 [0,1,3,17,120,2,6] 0x1934db9307b69e30f1874f6e0f4c369e6e57458326e28638a532c4289d183db882cd3a2938951ef1878d5db83aa6a66e03532a9964e3271,
n 51 6 [0,73,1,3,17,6,14] 0x148db86d3b7c61e30953e62ba294cb149a744289e2938951eeda76d2d5985dde49c63946394169a99bf1878c203532a9964e326ab847c5ddf5,
n 51 7 [0,73,1,3,4,17,2,6] 0x65c61e30c1edc1eda426dc98326d7a43657458326e294c54bce2144f183db45268a469ca8f4ddb83db83b30c23c22fe81d2706f48c728c7282f8c3c6aedc1d4069ab37532a9964e326a98a3c611f5,
n 51 6 [79,0,1,3,17,6,14] 0xd48a7686d3b6d24e1ce54f98ad30e294cb148d3a576a2938951ea6a66ed00eda80d4caa65938c9c453a453a4124e59c93827e97a50b1c27c275]
def nb56 : Array Node := #[n 51 6 [79,0,1,3,4,331,2] 0xddb836a60c739214ed30f064dc61d5630e979c60f6e24aed45234e61d1ed76e0ea036d5353371573c51e4e20ce1db8305a02af05229c3d04c3858350b7,
n 51 7 [79,0,1,3,4,17,2,6] 0x233473bed3877c1edc1eda429c98326bfa43656987160c9b8a53152f34aed460f6d149a291a72a3d68076abb707501a6acdd4caa65938c9c4183db83dbb30982714e914e9e97a50b18efc275,
n 51 6 [90,0,1,3,6,14] 0xd0a73348cc29da49496055f480abe4b2a4507ad74129a165b7b49ecb616944d0b082cd882162c7a88a16e95726bb6a9255db753411d7827504064bc502aea82f2e2cb05d51136f9249d2c49c9039792fecd03ec102ae24e0b04e89f7059278893aa2f5f358cabd524e6b,
n 51 7 [90,0,1,3,4,2,6] 0x1b2f48cc53b429c6693400b7d0602df02a7931fd283283d6ba094d002df83000fc13de4dcb06292c04f78153c96526268584166c410b6da1c190db617060b2dbda4f65b0b482c58f51142dda9a08ebc13a82005bedb016fa0eadb00a9e1354900a9e013de2815754179716582ea8fd9a07d82005bedb016fa0c7bb6c841e4802bc9602ef2510fe4b02ae38c782c13a27dc16263f445dbea8bd7cd632af544f9e6b,
n 51 7 [0,1,3,4,17,6,16] 0x1a830e570506d65704c07ffb601ffa0cfbb6c1303ec14850fd297064b00d7a5a60c9198a768538cc04c6c0adc7d824dda26e0809ef26e09ef26e0099c713725809ef00d792c9b9216db8c1a2db0b41c4d0b082cd88511580260e778596ded27b2d8592013de4dd11d7fc42c4dea836bdb35a0ebb6a9a0bf3c13a820001af09d400d7804f789b827526ea82f2e2cb05d51,
n 51 7 [0,1,3,17,6,14] 0x40e01d3e0103856e0d07b6c02b701324e080f2e013241a0f25864bca4fd9410c97f4dfbe82192f29a13263f94002624e013241a0f2d81326bfc4d7d82fb349b5f1042657100098938325e28d3be2e8e47e228325ee84c90683db615b826cdc09870e02750402070136b1404ea2817778384f809d51,
n 51 7 [0,1,3,4,331,2,6] 0x6e6f96bfc06cfe6e10f741897db097418f76da403be914e10a700ef8a748205b7e8303cb84ebe29c535e14e0e9fa4397f282fb7417d98702dbf83000ffec9b960c5fb2d59c755fdd594e38a4b63498c96526270ef881f6085b6d0e0c86db0b834409c2c9e1e0b15c4117f0b2dbda4f65b0b482c58f51142dda80d9e00e1c0b6fdb62dbf41d5b600038709aa4801dfa94daca6b29d4aa82f2e2cb05d51,
n 51 8 [0,1,3,4,17,2,6] 0x195c009870e026937f040addb656e830add03a466081c538cc20702b74195ba0729ef856e098d83147fd94104f7f4dfbe8209ef29a056e832b7277f9370099a5fca00131c702072481c9609ef29268af89afb05f669a53e20815ba0caddb60132b88004c02af02072481cb6103813de294a7e2e922fe22813dee8130e1c04ea0815bb6cadd0615b80040e09d42070136b1404ea281847831df809d51,
n 51 6 [0,1,5,3,17,120,2] 0x2720dd3a60df3a61b4f472e46b8a18e294ca1ca0cd36e0b8c3d04b1c8bb82cd3a2938951ec4244e3e4fe6a9a99b80d4caa65e30f1864e3271,
n 51 7 [0,73,1,5,3,4,17,2] 0x1906f906e9ce1a4365c8d714a62a5e61cc182e305236fd04b1c97745268a469ca8f62122711837c8a27c05df08bf997498b7d231ca31cad2b7082ea0df3501a6acdd4caa65e30f1864e326a8377c0bbf5,
n 51 7 [79,0,1,5,3,4,17,2] 0xb9181723491a17486ca4755c5298a979b48d0639df3409fed48a734a30e04bf91a29345234e547a4aed8d48c0bd4069ab37532a995a01daac64e2cdd91929bc26144fa453a7a5e94256ed0b070fc275,
n 51 7 [0,1,5,3,17,6,14] 0x1970a700074f8f72683837507247b81b8260519339496c693192ca914e5fb86e9cb970c5a328026a0e04c910380e9f15b81c380269b0c97ba03a7e8dd01d3e165b7b49ecb61694485c2f0c1642f1c344ae2009a83858b1ea2285ba03a7c14603a7c4c9a83754909b3704c70e09d586081d529b594d653a8a070e0981d3ea82f2e2cb05d51,
n 51 8 [0,1,5,3,4,17,2,6] 0x195c026051933856e06eadd763dc0dd281d229ccb853a0714e91970add76add039557d2bb098d85197aa4ea3e9549c2b7bb45d1d572dd8b465004ce38a4b63498c96524015b832b8e1c013097081c940e14e65704f7ba657a374caf133e7c40a3318fa206e8776430370bbb44ae20098055e165b7b49ecb6169058b1ea2285ba657051995c131c382752670adc0dd5baeea06e0081c275103d4a6d653594ea281c3826caea82f2e2cb05d51,
n 51 8 [33,0,1,3,4,17,2] 0x56e232b76400add92b761856e098d8015bb256e730adc598004c000f0002fc9002fc96447f292056ec95b88c026571000985fde0005f92005f96c002fc447f148e7f174a0ff114447f740adc4656ec856e000017e09d4002fc04dac5013a8a1157e1ad5e027544adf2bc186570e57086576e576865768538657330a70caed7432b85d0cae1058657682c32b872b8432bb72bb4657,
n 51 7 [0,1,5,3,4,2,486] 0x3b74b002bd27e2f2402ef4b38bfd2c39bca6d860005be8b030fc0016fe5160aef8b2e452580aef04ef92ca48406cf689734e1c212e005bec80b7d76dc9a14e66919853b526ba1282eb458813859cb7c163ef138c3c2c05d0f2430170bc82cb6f693d96c2d20b163d4450b76268584166c416b0bd7ea672f5432af6b37efeac9de18ed9ab0cec9acdaa49da6c02bbc502aea9a1dc20ee6d42a82f2e2cb05d51,
n 51 7 [90,0,1,5,3,2,14] 0x2c394971694592ca91475e2f0d163ae561b429ccd2330a7692005be3ae02dfa3263fb4eb9ae84a0bad142cb6f693d96c2d20b217433ae432170b3ae0b163d4450b76268584166c412ae484d52426cdc00b7c75c26579fa8eb810d78a02ae0022f82750aa0bcb8b2c175444dbe4cda5a6c9039792c7bb0e6ceba6d863dc75c0aba6cd98e14c7366c29b0582744fb82e6e29b545ebe6b1957ab366b]
def nb57 : Array Node := #[n 51 8 [90,0,1,5,3,4,2] 0x5bec30b0e680f61805bec805be730a4f16730a4e5258a4eb0e4b149c02df5d8599a5fd761b2f6b20b0e4ac385386cbda482938aa4ee86cbda2805be23425fa1b272af4311805bec82c392b0e5b161c149dd5271452700073f519a0d9782016fb2166669f6402df118b0e59d4527161c149c5527136b149c00117d4668365e084cef84b3789e582c163bc02df642cd32dec805be2305872580a4e04c01b2f340117d4668365e0d98ca7c16166560b02cc0c00587,
n 51 6 [0,1,5,3,17,201,2] 0x27386cb987386d3d1fb90d717cdd55f5b9833526dc1342d05a1791774469cfb859f385f4c5da0b08f93f9aa6a66e03abed5f5a16842d975,
n 51 7 [0,161,1,5,3,4,17,2] 0x65cf2e69ce1a437dc8d77556ea5e6dcc182682936e682d0bc8bb9f7059537c2d269c17d317682c246a4f9b30177ca9be65d2681f494adfb95c073f6a3573cd4069ab37abed5f5a16842d96a8377c0bbf5,
n 51 7 [95,0,1,5,3,4,17,2] 0x172302e4692342e90d948c6b8a53152965691ed82682936e69461c097f230b3ee0b236785a469dc5ca16d0586a4605ea034d59ba9954cad0b4216cbab2e64766132ae9694b4bb1650b42d45aead75,
n 51 8 [0,1,5,3,4,17,2,16] 0xa4e01376e26edc133ee265615b9cd5b8f38f739a400be94b32e4b002fa5a465c2b739ab739749cc26360015b8293c5d278b004c83a2c96527002f92e2c96d1b4395c1a30b595c2b739ab7a3277fb4e6012fc0136f7685399a46614ed49a90e18b0521da8b0b343785c46f9e88dcbe216682f0b0addcc863e6f430b7344560098587e165b7b49ecb61648a4f1689417e2168b89a161059b104136b136b04ea2750adce6adc79ea7300002f84ea0017c5274582754580097e09d42a82f2e2cb05d51,
n 51 8 [0,1,5,3,17,2,14] 0x65c02b704c6c002b704e6cadd8615b804c90fb7c9621af292056ec32b73970099a03ca00134d804c90fb7c29c1d3ed240add8656e555f29ef83a7dac3099c00269b086bdd074f8451fe785d074fb45009921f6f96c0026c32b721700995c400269b086bc528d7c5d27efc45086bdd03a7cd293f8582551f0b340e9f0426482750adc1366e056ec304ca93e15b8032e026d62809d450099c04ea08199f84ce7809d51,
n 51 7 [408,0,1,5,3,4,2] 0x961cde536c30005bec80b7ce65c8a4b015de15af25949002df6405bebb6e4d0a73348cc29da935d094175a28580ba1e48602e1790596ded27b2d85a4162c7a88a16ec4d0b082cd883564edcc76cd4e6764d66d524ed36015de2815754d0ee107736a154179716582ea88016f9cc05bec9c6fce63c4f24015e4b0177926bdf2583b70973400de0fd9a25c1194f82c13a27dc16074f44a91ea8bd7cd632af54099e6b,
n 51 8 [0,1,5,3,4,2,131] 0x9eeadc8c13dcbdc000013dd3c3e5004f710702b764adc79c2b703d724f5c960aef2929ef461004f709702b764add7626ff6b207ae49eb85389bfda4815dee89bfc228e53c2e89bfda2a7b95c4013dc032f02b764adc05c2b703d724f5cb61eb815de28ea3e2e8dafe22815dee84dfe68e2bc2c11e47859a137f829ee060f8015bb0cadd90adc0f5d3615b87ae026d62809d4500e1c04ea08129784f4f809d51,
n 51 8 [189,0,1,5,3,4,2] 0x2b71195bea79b002b71195b9cc2b706a725a9c963c5f292056e232b7037156fb4460d4e4b538538ab7da4878bee85985d156fb4502b73995b88c2b706a725a9cb6353878be29c9fe2e9c87e22878bee82cc1599a156f82056e2304cec2b706a74d856e353809b58a027514001f7c04ea08655784ee7809d5100013dc02b701376e2809907142adf3401f7c04c4b8202656880983b3d10adc006a7,
n 51 9 [0,1,5,3,4,17,2] 0x2b7644d375e23132517b256e232b761819735bfb0c0cb8f1bccb8d815b9ce93c5b26b6f8b3995bb2b368cf9693a988384c935ea749ca20e032e48cb92e939492b75de57356fb26acf355faef2bb590099c26469f6e57084b80cb9232e14f95da4a93bb95c229aabc2ee5768a56e23426fa1b2836f431195bb2b3637fc40177c264e0f0b598065e032e48cb96c19752714d53f174b4bf11549dd65734d4de1609a93c2cd65704add913357788c4cc79ec95b88c00065c78df5065d49ca766d6289b594d49c50099c4ccb3e6b2b8200bbe0387e27960b00ddf,
n 51 8 [0,1,5,663,3,4,2] 0x5d3d861e1e6d860ba7b20ba79cc69bf16c84ce60ba7b20f0e1b28c238d37ca1b05d3d90988c26c82e9e230139de1c36273869be53518a02641c59ced5d89ce135d84e7686c4e77870d84e76ba139f8dd139c2670009b2131182e9ec83c386de1da600a375462869bee84c277f00098895e09cee34e7344e705d3d90988c26c82e9e2307870dbc38538f0e026d62809818a000000013384dcf8635f809d51,
n 51 8 [0,1,5,3,648,4,2] 0x194f6186479b618329ec8329ec84c4655ddbb20ca788c03f76472583f7533987ee133983f7532587eec8e4b009bf728004d909aec96ded64191c96c8e1b009d1998004c25c0fdca67eeab25b7b4a60136426230653d906470db23b4c0260d6f8004c1a6f03f7559fb94c3f70003ef519a25b7820ca7b2131184d90653c460c8e1b647258c8e1fb8c8e0007ee26d67ee530fdc0007fc04ea084d2f84dc7809d51,
n 51 7 [0,1,5,69,3,4,2,97] 0x46369b0da6c6ca5317235c51b04720e784c45f205f23736373658b2c58073401f37668039a5187047d1e0b627785e40b82c6db382fa50b45a1689c0c76a8eea007f546d4caa6ab2d500ed55975,
n 51 7 [12,0,1,5,3,4,2,97] 0x231b4d86d36365298b91ae28d82385c60e60c11987a094ca5e0b301785e40b82c6db382fa50b4ae161031daa3ba801fd51b532a9978c3c610b65d48b84c835e05f205f2f5c45c6cbd2f4d472eb975,
n 51 7 [0,1,5,3,15,4,2,97] 0x46369b0da6c6c59fe13117c817ce98de98d94a62e4f38a3608ee84d0730668cda6668cca30f149a3902e88de9c41658b17685b1031daa3ba801fd51bab2d52a995a16864e3271,
n 51 6 [9,0,1,5,7,2,97] 0x23eaaddc86b84d07306682d8a4d1c8178f1747ad0b6203f354775abed5f5a16864e327108e13047c81708fa7d15a16842c11eb975]
def nb58 : Array Node := #[n 51 7 [9,0,1,5,3,4,2,97] 0x118da6c369b1beaaddc8d7746c82ffd09a0e60cd199a0b629347205d11bd38f178f5a16c40c76a8eea007f546eafb57d685a1938c9c4fb84c71fe05f205f3a637a6362b42d082f2eb975,
n 51 6 [0,1,5,54,7,2,97] 0x23eaaddc9e7ebcd2c11f37611c5ecd85c60e6ec3d08c39b105a392ee0b442c061e0b2182e2034b54775abed5f6a11c0d1fe30f1842e2171,
n 51 7 [0,1,5,3,54,4,2,97] 0x231b4d86d363775c2622f9bbc8dcd8dcdf556ee4f3ba3652ffe8a171839bb04c1c26f4261e20b4725dc1636d9c860b21a217105c40c76a8eea007f546ea6b57b57de30f1842e2171,
n 51 7 [0,1,5,3,7,2,97] 0x173e364b9b0757a6c96367aff0d8f3cde5363ce36c84725802620e0279ec84f3c79c23b207ae15180264b013cf64279ebb6e4d0d866c10db53602efe11c1297f85a08f126a3c2d2c162947c4961602e8792180b85e416d388da2d30b1b05823c482fe88238177f89a161059b106a4b3b05a7c00031e131db204f3c13a86c133b0d80bbf823827508ea9a1dc20ee6d42a82f2e2cb05d51,
n 51 7 [375,0,1,5,3,4,2] 0x6ce5e6f29b39700015ec802bce65c8a4b631b3192ca1b000af64015ebb6e4d0d99a58cc36d4b35d094175a28580ba1e48602e17905b4dec6cf6d30b1b058b1ea2285bb1342c20b3620d593b731db35399d92ea36a92cec3602efe2815754d0ee107736a154179716582ea8800579cc015ec80002bc05de9b21b786c1db84b9b75c1fb344b828cdf058b3fd1332f82c71fe8824fc760000af,
n 51 8 [0,1,5,3,4,2,97] 0x27b805ee0f5e6cadc00bdd92f77af3617b84d353e50009883817bb25ee3ce17b81eb86cf5cf79e11c027461000984b817bb25eebb14dfb5903d74d9eb86c537ed4d82efee8a6fc22a0b3c2e8a6fda284c0f5f0009831de05eec97b80b85ee07ae1b3d76987ae0bbf8a7b9f8ba7b8f88a0bbfba14df9a7b7f0b04f6be1668537e085ee1eb8005ee099d97bb217b81eb86c13a87ae026d62809d4500e1c04ea0865d784d6f809d51,
n 51 7 [136,0,1,5,3,15,4,2] 0x6c8c7388f0c8f0f4c6f4c6ca46e628d823bad23db3466d33346651878b991a237a7105962c5da16c6a3ba801fd51bab2d52a995a16864e327164913018bc63fea65532b42d0c9c64e203,
n 51 6 [136,9,0,1,5,7,2] 0x1d230e7691ed9a0b6275c8e3c5d1eb42d8d4775abed5f5a16864e327108e75c8c23e9f45685a10b047ae5d59abed5f5a16864e3271037984713f3,
n 51 7 [136,9,0,1,5,3,4,2] 0xd91873f48eabba36320feb48f6cd199a0b62e64688de9c78bc7ad0b6351dd400fea8dd5f6afad0b4327193891b991b9e98de98d8ad0b420bcbae5d5926afb57d685a1938c9c40c046f1b8789f47,
n 51 7 [136,0,1,5,3,7,2] 0xd8ebcd91a6c75c000c788c031e3ae11c466a700031e2300c781bb48cd0d866c10db53602a7e11c1b30b411c2c468675c86230b3ae0b69c46d169858d82c11e2320f4411c0a9fc4d0b082cd8820031e23099dd44609d436099d86c054fc11c13a84754d0ee107736a154179716582ea884f3c173f900153f2582e7d20054fc2392c173e9641c11d2cd4ce1267352c24b0581fbe203f782d2d10b4f82e7c0d2d5,
n 51 8 [136,0,1,5,3,4,2] 0x17b88cbdd86005ee232f73985ee0d4e1b6a71d978470a9f943605ee232f7037155fb4460d4e9b6a70d8aafda9b054fdd0b30ba2abf68a05ee732f71185ee0d4e1b6a7698d4e0a9f8a3a5f8ba3adf88a0a9fba0b3056668557e0817b88c133b0bdc1a9c3609d46a70136b1404ea28003ef809d41094af031ff013aa25ef3df20d4f3dd200a9f94c4f701320e28557e684f74ce684f7e8e0b09ee02ff0584f7067fcf7030370f,
n 51 7 [8,1,5,69,3,4,2,10] 0x23001fea1bc8021e5298b91ae28d823e5d72ea05f205f23736373658b2c580736adcdd9a00e69461c1cb05d42f205c1636d9c17d285a2d0b44e03c9da0b92a65531d83b8ec03b403858870b3b,
n 51 7 [8,12,1,5,3,4,2,10] 0x46003fd43790043ca5317235c51b0470b8c1cc182330f412e582ea17902e0b1b6ce0be942d2b85872eb97502f902f97ae22e365e97a6a203c9da0b92a65532f1878c21621c2c763b4f133b,
n 51 7 [8,1,5,3,15,4,2,10] 0x11800ff50de4010fcbae5d40be40be74c6f4c6ca5317279c51b0477426839833466d33346651878a4d1c817446f4e20b2c58bb42d880f27682e91d9c51e3b2a995a16864e3271,
n 51 6 [8,9,1,5,7,2,10] 0x47d55bb90a1fc26839833416c5268e40bc78ba3d685b108f5cb047c81708fa7d15a16841606f31df9d5f6afad0b43271937984713f3,
n 51 7 [8,9,1,5,3,4,2,10] 0x11800ff50de4010feaaddc8d7746c767fd09a0e60cd199a0b629347205d11bd38f178f5a16c72eb97502f902f9d31bd31b15a16841603c9da0b9357dabeb42d0c9c64c763b4f133b]
def nb59 : Array Node := #[n 51 6 [8,1,5,54,7,2,10] 0x47d55bb90043c23d41a3e08f9bb08e2f66c2e3073761e8461cd882d1c97705a216030f0590c17103258ed2eafb57df325847e30f1842e2171,
n 51 7 [8,1,5,3,54,4,2,10] 0x11800ff50de4010f6bab5d6ef37791b9b1b9beaaddc9e7746c6a7fd142e307376098384de84c3c4168e4bb82c6db390c1643442e20b880f27682e91d83b8efb57de30f1842e2171,
n 51 7 [8,1,5,3,7,2,10] 0x26479546d5004fec363cf3794d8f38db211cd6009aa0031ec8063c79c23b207ae1518026a800c7b2018f5db72686c336086da9b020cf08e08d4fc2d0478b2c2ea0b65c550b01743c90c05c2f20b69c46d169858d82c11e23b3f4411c1067c4d0b082cd882169f044bd2ea4b64263b6400c780419e098020cf04704cec11d2cd0ee1077352c24b059483e2290782d2d1,
n 51 8 [8,1,5,3,4,2,10] 0x4c8c02f707af36a87ae05eec97bbd7008785ee13358004d502f764bdc79c2f703d70d9eb91ebc23804e8c20013540bdd92f75d8903dac81eba6cf5c36240f6a6c20cf74481e114adfe174481ed1426cb0009aa05eec97b80b85ee07ae1b3d76987ae10678a3e5f8ba3fdf88a1067ba12079a3fff0b04801e1668481e082606017b826765eec85ee09a40ed3c04c671e28099d8a01c38099d820260e8f4404ced1,
n 51 7 [24,8,1,5,3,15,4,2] 0x364639c47864787a637a63652373146c11dd691ed9a336999a3328c3c5cc8d11bd3882cb162ed0b6205bf1d91a4766eef8ecaa65685a1938c9c59003faa37565aa5532b42d0c9c64e20350f5,
n 51 6 [24,8,9,1,5,7,2] 0x3a461ced23db3416c4eb91c78ba3d685b108e75c8c23e9f45685a105f98efceafb57d685a1938c9bcc2389f9b357dabeb42d0c9c64d565d407e75,
n 51 7 [24,8,9,1,5,3,4,2] 0xd91873f48eabba3633efeb48f6cd199a0b62e64688de9c78bc7ad0b6246e646e7a637a6362b42d082c0b7e3b2326afb57d685a1938c98ed39be2676c801fd51babed5f5a16864e326ab2ea0364f5,
n 51 7 [24,8,1,5,3,7,2] 0x6c75e6c8d363ae00063c46018f1d708e2335380018f118063c0dda46686c336086da9b015bf08e0d985a08e1623433ae4311859d705b4e2368b4c2c6c1608f119f7a208e056fe268584166c410018f1184ced2c4600adf8260056fc11c133b0474b343b841dcd4b092c1640ef8881de0b4b44279a88c13a86c13fb0d80adf823827508ea9a99c24ce6d42a82f2e2cb05d62a92ccb8ec0018f,
n 51 8 [24,8,1,5,3,4,2] 0x5ee232f7618017b88cbdce617b835386da9c7e3e11c2b7e50d817b88cbdc0dc64ded118353a6da9c36326f6a6c15bf742cc2e8c9bda2817b9ccbdc4617b835386da9da635382b7e28fcfe2e8fdfe2282b7ee82cc1599a19378205ee2304cec2f704d200adf94c598099d8a000fbe0267608098357d10133b4413c8035386c13a8d4e026d62809d450c9bcd007df013a82027968809d510bdc006a7,
n 51 7 [187,8,0,1,5,3,4,2] 0x3791d72e46b8a3608edcfd9a00e69461c2c860b1b6ce0be942da1644f573cd400ff51b532a995a01daab2eb973cb992a65532b403b40385a185a180c463736373658b2c582d1cffa21687975cba97f3c2631ff,
n 51 8 [8,0,1,5,69,3,4,2] 0xdb0e6f29b618db2539c5e516732b23b386d4611ca1b5ee233d27b251af7647674df670d9974dbf7168d17462bf745b5764e728db9343601e6c01c36d9b35d273a8cc3b45000fbc2c4621f210e230b647670df67698146ed18a16e80001f7939eac966400f66a233b3acea767a94daca6b29d4aa84f2c0ebecb09d4075f139c01e739b500ea82f2c43b2c175087c2ec9667b5f642cd20518b465314613028c075f139c01e739a25c01c2e5e0b0a678870533c16172f0870767,
n 51 7 [8,0,1,5,3,124,2] 0x361cf3794d8738db2539c5e516732e5d01f7f4a36280fbcbd0d85760593c8baec3904366736330d853666e84a0ba66285873887c84387385e416d37ce367ced30b1b058af9fa7ce285baf9c01c2c20b0077ce0d5922e1ce45d9a8738053c9ebfa8daa278f8278fa94daca6b29d450164f042c9ee3a85505e5be76582ea7ceb6c9170e722ecad87393a7c0faf5b1b2d89e3e000fbc501f794d6c50164f042c9ee35b049d3e0b5b7ce5b058573e70687,
n 51 7 [8,0,1,5,3,4,2,147] 0x191b4d86c8c39fa2ba8b146c11c239ff68247f608cc3d04a16430590c1636d9c17d285a570586acb548c0bd400ff51b532a9978c3c610b65d4138dc3c4c74fe05c8c0b9192a65532f1878c21686168603,
n 51 8 [8,12,0,1,5,3,4,2] 0x1b61cde536c31b64a738bca2ce65646871b3180fbc23943615d939ca30e410d99cd8cc3614d99ba1282e998a162310f90871185b234386f43b4c2c36007dee80fbc500003efab2598fffd9a88cd0eb3a9a1ea536b29aca75144e70673b8ea154179621d960ba843af711803ef3ed788d7bb234386f4380fbcfafe65c36fdc501f7ba03ef15fbbb39c07ded0139c04df6583ebea07d7b2c09beada764b33dbfb216690007de280fbca60b7f144e70673b8c4b82116f0582d3c438169e0b08b78439a1c001f7809be03ef09845bc04df,
n 51 7 [8,9,0,1,5,15,4,2] 0x6f21cfdc8d7746f4fadcc19a336f4d338e48d11bd38b8bb42d8d48f35003fd46eafb57d685a1938c9c4b9232823e99404df1876958b8a532e48f2464d5f6afad0b4327193880d4caa65,
n 51 6 [8,0,5,15,4,11,16] 0x2c4c5c6ca11c36d38ba2ee0b0d7d31bd31b69461c26c5a336999a66a65532c9c64e2007fa8dd596a85a1532a9964e3271244c468ff6ed0b4203]
def nb60 : Array Node := #[n 51 7 [8,0,5,3,15,4,2,11] 0xc8db4c36461ce0b897ba18bbe98de98dc4a62e5231d0f8a3608ee84d8b48f6cd19b4ccd199461e4e326a91817a801fea37565aa5532b42d0c9c64e205c8c0b919226233fa1a9954cad0b4203,
n 51 7 [23,8,0,5,3,15,4,2] 0x37950704bf90f3a637a6365c8583c51b04775b9833466d3334665187ab9e6a007fa8dd596a954cad0b43973cb992266a8fa1a9954cad0b420323446f4e20b2c4c5da16a29345271,
n 51 6 [8,0,1,15,4,6,16] 0xd28c38d9411ccda66d74b06d33699e98de98d96262ed0b511bd3882d4caa65685a1003fd46eacb563271532a995a16849130e67c9bc9c64e203,
n 51 7 [8,0,1,3,15,4,2,6] 0x3233699b46e0c49da66d33db83db83d31bd31b2b4c38b0638cf146c11dd685a8c1eda237a7105962c5da16abb7075003fd46eacb54aa65938c9c5a16860f6e0f6c9130ef3c4e1ea65532c9c64e203,
n 51 7 [33,8,0,1,3,15,4,2] 0x3791ce23c91e74c6f4c6cb973146c11dd8e48d11bd3882cb162f523cd400ff51bab2d52a9964e3271c91e48c9132713cfbbea65532c9c64e203833466d333466518709a09a09a1,
n 51 7 [8,0,1,5,15,4,2,16] 0x191b28470db98ebba52f78b0d7d31bd31b694c39ae638cf3466d3334ccb13170583c743e88de9c416d0b62a655355ccf3d400ff51bab2d50b43271938a9954ca79dccf3b99226287fc5b42d0c9c64e203,
n 51 7 [8,0,1,5,3,4,2,143] 0x3236d30d91873f45231ae28d823999a3323db346669461c2d121a237a712c4c5da16c6acb548c0bd400ff51b532a995a16864e3271130b5bc0ebe05c8c0b9192a65532b42d0c9c64e203,
n 51 7 [191,8,0,1,5,3,4,2] 0xde541ca8b146c11db983346669461e243446f4e25898bb42d8d70f35003fd46d4caa65685a1938c9c73879c3254caa65685a1938c9c40623d31bd31b74b16d3369982e287975cba97f3c2631ff,
n 51 8 [8,0,1,5,3,15,4,2] 0x6d873794db0c6d95ee233f27b23b5f11af7647a70dfa7699970d94e63f7205f9ccb915fb958c6cc6fdc23943631bf7efd2809bed5d9207d923ffaedb934366736330db536003ef368da669ced0c709410c768b111921bd924f788e3945a6f6367b69c436007ee31bf88fdc003efa33620d591fbf88c7fbecd4463d38a8fea7a7a84f2c0ebecb09d40ebea94daca6b29d45001c7e8cda85549e5c59693aa2a1d91d6f88cf71eca8711d27151fa4155e36eb09818bc0ebe031784fac075f0fdc57ee5320e2800e3f466e7704155e930317c4062f4982abd107a7,
n 51 6 [8,0,1,5,7,2,98] 0x19eb4dd230e709a091ed9a0b41611d121c78ba3d685b1ab2d52302f5abed5f5a16864e3271f308e26f32302fe757dabeb42d0c9c64e203,
n 51 7 [8,0,1,5,3,4,2,98] 0x3236d30d91873f516ea2dd1b2447f4268247b668ccd05a1643448688de9c78ba3d685b1ab2d52302f5003fd46eafb57d685a1938c9c4ab8dc3c4c74fe05c8c0b919357dabeb42d0c9c64e203,
n 51 6 [135,8,0,1,5,7,2] 0x7721aedcc19a0b62438f1747ad0b6353af9ad5f6afad0b43271938f99d7cf9d5f6afad0b4327193880c47a7d15a16842c11eb9608e13f3,
n 51 7 [135,8,0,1,5,3,4,2] 0x1bca83f7235dd1b183ff5b9833466682d890d11bd38f1747ad0b63573cd400ff51babed5f5a16864e3271cb9e5cc9abed5f5a16864e32710188f4c6f4c6c5685a105e5d72c04df09f47,
n 51 6 [8,9,0,5,7,2,11] 0xcb8bc5d230777c26c5a47b6682d938c9aa4605eb57dabeb42d08582390c23e9f45685a08f5cbac9c64de64605fceafb57d685a1037984713f3,
n 51 7 [8,9,0,5,3,4,2,11] 0xc8db4c36461cee2f1748fdbba36332fe84d8b48f6cd199a0b64e326a91817a801fea3757dabeb42d082c8d0c5df4c6f4c6c5685a1cbae5d64e327102e4605c8c9abed5f5a16840c2e0f431343,
n 51 6 [23,8,9,0,5,7,2] 0xee435db9833416d4ebe6b57dabeb42d084721847d3e8ad0b411eb975f33af9f3abed5f5a16840de611c4fcc47c5d1eb42d452710584745271]
def nb61 : Array Node := #[n 51 7 [23,8,9,0,5,3,4,2] 0x6f2a0fdc8d7746c711fd6e60cd199a0b6ae79a801fea3757dabeb42d0825fc879d31bd31b15a16872eb975cb9e5cc9abed5f5a16840c500f43134323446f4e3c5d1eb42d4527105af745271,
n 51 6 [8,9,0,1,7,2,6] 0x320b42dec180abed0b5183db8f1747ad0b55db83ad5f6afb271938b42d04783db08fa7d142c11eb975685af3db83f3abed5f64e3271037984713f3,
n 51 7 [8,9,0,1,3,4,2,6] 0x3233699b46e0c49c2d0b7b064ddd1b1d87f5a16a307b688de9c78bc7ad0b55db83a801fea3757dabec9c64e2d0b43b707b707a637a636282f2eb975685a183db83db26afb57d938c9c40c3b1f16bf89f37,
n 51 6 [33,8,9,0,1,7,2] 0xee435e39238f1747b523cd6afb57d938c9c423e48c23e9f450b047ae5d7cc8f3e757dabec9c64e206f308e27e706682d09a09a09a09a1,
n 51 7 [33,8,9,0,1,3,4,2] 0x1bc873f7235dd1b1d77f63923446f4e3c5e3da91e6a007fa8dd5f6afb27193891e48f3a637a636282f2eb975c91e48c9abed5f64e3271030cefc73fe26251f833466682d09a09a09a09a1,
n 51 7 [8,9,0,1,5,7,2] 0x7475e2f28b1d7eb2d5d8ebbd91d87aedb935d0c582eb5171118e23d9199788e2cd1b4e3d45a746e8007df466c41ab233ef118ecfd9a88e8d575eaaaba3740041fa336a1552797165a4ea8847118c1fd9244788c23b265da611fa08ed332ee8007df466847041fb823b2c449f50893d9611d5f364641e2320bfb3e62320eabf3ebcd5641dd00107e8cdf30bcd261f3f883e7e93f3442dbbcc265611c5613f3047,
n 51 8 [8,9,0,1,5,3,4,2] 0xdb0e6f29b618db3d39c5e51673ee5d7efd1fbdb77ee4b2fe86dabb246fb2561f5db72686cce6c661b6cd9ae862c175a8b888ca6bec922bc471ca2d37b1b3db4e21b0fdc637f11fb8007df466c41ab23f3f118f97d9a88c5b7172fd4b6f555b5f4d6ababa0020fd19b50aa93cb8b2d275457b88c71dec9f9fc46bdd916dc376dda665c36fdc637e5026fba001f7d19b39c107ee026fb2c1f5f503ebd9604df5593b23a5f119ee7d964e23a4e2e5f480fddd7eeab20ee80083f466d370408de93072fc40e5f49811bd10b6e023784cac09be2b09811bc04df,
n 51 7 [23,8,0,1,5,3,4,11] 0x36d31be8ae8d82384d046669461c097fd31bd31b2f4bd685a1ab2ea007fa8da9954cad0b5565d72e7973254caa65685a14b4f91f9e86030137f4c6f4c6cbd2f5a16845df2eb962301723,
n 51 6 [8,0,1,5,7,11,16] 0x1908efdc508e1b698db41684d0b4168474317705e98de98db42d0d4238347d565d400fea8db42d55975f3258474b3ae79d2c893e364b42d2591bfe9603,
n 51 6 [8,93,0,1,5,7,2] 0x3a461ced23db3416c4871e2e8f5a16c6a4605eb57dabeb42d0c9c64e2c91847d3e8ad0b421608f108f5cbaf991817f3abed5f5a16864e3271037984713f3,
n 51 7 [8,0,1,5,3,7,2,11] 0x191b6986c8c39c981e08efdc23918dc7c238a134123db341341682c8d0cbbe98de98d84719978472185a1ab2d52302f5003faa37508e068fb42d559754b14a3c964605d2c893e364f992c23b42d258a51e9603,
n 51 7 [8,0,1,5,3,4,11,16] 0xc91bf71b231ce1b698d8ae7161af1636371f1b682d09a08ccd05a46862ee0bd31bd31b7b71d0f90c2d0d4d6ab2ea007fa8dd4d6a85aab2ea05c8c0b919e7733cee693c78b138b685a146479121e8603,
n 51 7 [8,93,0,1,5,3,4,2] 0x6c8c39fa46e6e8d9303fad23db3466682d890d11bd38f1747ad0b6352302f5003fd46eafb57d685a1938c9c592373d31bd31b15a168416871cbae5d40b918172326afb57d685a1938c9c40655d1c7e262a9f,
n 51 8 [8,0,1,5,3,4,2,11] 0xc13d7be48c04df1b92e37a665da725f4c6ccb86c85e6c8d3642e3623e9837fa57ee28ed7cbd3f70bdc8d16547f8b288c4971b31928fc2394361a30b6739b46d0a7385ee235ee06ed2334366736330db66cd742505d68a005ee304f4317b892e1b92ed3431b218a48af7493de2a1f486688708439a8608279603af827501d7c2f711af7017a88c92e13a925ea536b29aca75140036f04ea088defcb21827521826037f01d7c130ae03af85ee235ee02e3dc461348167c6cf1ca615c504de38a001b782735c104c06fe4304c0b3e430497,
n 51 7 [8,0,1,5,3,238,4,2] 0xde6839cf223d31bd31b2e5cc51b04775b9833466d3334665187890d11bd3885a243898bb42d8d5cf35003fd46eacb54aa65685a1938c9c72e7973244c3e9e55d281ea65532b42d0c9c64e203,
n 51 7 [23,8,0,1,5,3,7,2] 0x37950708f93ae11c56e60cd04d05a097f43ce98de98d8471c478472185a1a9d7cd400fea8dd42381a3ed0b5565d52cebe52c893e364f992c23b42d25984de960311e98de98d847183f8477eed0b420bcbae58345e134b]
def nb62 : Array Node := #[n 51 8 [23,8,0,1,5,3,4,2] 0x36c39bca6d8636c94e7179459ccac8c6e36632547847286c2f7657baedb934366736330db66cd742505d68a17b8c13d0c5ee31b86f1bb4d0c6c86294d7dd24378a87d219a21c210e6a18217b9cd7bb353998dc27531bd4a6d653594ea2800a5e09d411269f964304ea430bdce6bdd91ee7309a40afe36d2e530ae2827a5c50014bc130027820985abc8609815fc866370bdc609e4606370de37699970dbf71471dee9efbc57eeece73407de0d19b39c105ee026fb2c1f5f503ebd9604dfa809be2b004c057f,
n 51 6 [8,0,83,1,5,7,2] 0x1dc86b87283e8461c8f22ee31fa31c86124cbc23e41b8471463f5a7ee105d48f35abed5f78c3c6ab2d508e224faf991e7ceafb57de30f1bcd0c48bef308e27e603,
n 51 7 [8,0,83,1,5,3,4,2] 0xde439fb91aee8d92affa1cc182330f4230e479177d31bd31b18fd18e430913837c837ce98de98d8a31fad3f7082ea479a801fea3757dabef1878d565aa04df07d7d724792326afb57de30f184503e2b1f8503e04df13e8e03,
n 51 6 [99,8,0,1,5,7,2] 0xee439c397df4230e1792ee0b442e20b8d48f35abed5f78c3c610b885c52c8f29757dabef1878c21710b880d762f62cd084700c3c2d0c23d40d1f79a5847,
n 51 7 [8,0,1,5,54,7,2] 0x1d1d790f94871d7eb211d7652df64a308ec99774000c7e15d8063f28c2cd1ba19b05d00c7e07ee162343c90c4617905863c7a886385ba003ef05823a192afd0c031f81460d592cc6a7ecd44628faaaac5184dac239ac2750470063f040c7ee3a85505e5c5960baa296c96652ff652c4641d5697d25aac5184c0a30470063f040c7ee34b092c162f2f885e5e0b4b440002f,
n 51 7 [99,8,0,1,5,3,4,2] 0xde439fa8b746ca5bfd0e7ec13070f4230e1792ee0b1b6ce0b442e20b8d48f35003fd46eafb57de30f1842e2171c91e48c9abed5f78c3c610b885c406bb1b9b1b9b17b1668473fe16861686d756ba87c3c2607df,
n 51 8 [8,0,1,5,3,54,4,2] 0x36c39bca6d8636caf75d9bdfd928d7bb20005e9b001786ccba6fa7390f948739f72ebf7e8fdc005efdca31fd0d827385764e728c390436c1e6cc1c3614d803f704e70b11a1e486230bc82da6f6367b698586c01f781467cff21863c7a886385ba4e7028c1ab25995bfd9a88c0017acea000bea136b4ce6b09d533aaab6be9ad575744e70673b8ea154179716582ea8ed764b34167b2166914613028c99c3f775fbaac83ba2738339dc625c10e0f82c31bf10637c161c1f440002f,
n 51 7 [736,0,1,3,4,2,6] 0xadef48cc6c21b19a410275f837f700ef9274a0ca0f4cdd04a330275f83000ffec9b960c525b1a4c64b29310070b082c01e2085b6d0e0c86db0b830596ded27b2d85a4162c7a88a16ed406cf0387004ebedb13afa0eadb001df1b549003bf529b594d653a95505e5c5960baa2b0bf01b3f9b843dd0625f6c25d063df6c1d3f22e29f9ba471d5615c5fb559c7179b82c049f10093c17cdd10387,
n 51 7 [8,0,73,1,3,4,2,6] 0x3233099846e0c49cae8b064dc51b04788513c60f6d11bd38951e9bb707b707a637a63631ca31ca0be30f1abb7075003fd46d4caa65938c9aa2d7f3e8fd78c3c6183db83db254caa65938c98111e2d7f13e6e03,
n 51 7 [8,79,0,1,3,4,2,6] 0x4600e1b68dc189395a61c58326e28d823a576a307b688de9c4a8f5a01daaedc1d400ff51b532a9964e3271060f6e0f6c6f4c6f4fa5e942c270f09d5a01da01e0f6e0f6c9532a9964e3271030363c4e1e26024f,
n 51 6 [8,0,1,7,6,16] 0x6a0c211c141b411c6c11c0abf0602af8238fb046da1b07ecd0b0478c1a208e168389a161059b1042da711b45a6161baa0dac239ad07508ea9a0bf3c13a8209d436099f7505e5c5960baa209a584725a0cfb823a59a0bf3c134b040081f04ce386d2c16475f888ebe0b4b44001af,
n 51 7 [8,0,1,3,7,2,6] 0xc7e3ec11b686c1fb340063e0dfdfec938da0c23820207fec108e6800c7a0c031e081f1df7847418103c4d0b082cd88216db438321b6c2e0c16d388da2d30b1b05823c4761e88238081fa9a38704ea0800c7b6c031e83ab6c13a86c1303ec11c13a84754179716582ea8a59a38704d2c10018f6d84f3d0696db00207c1300103e08e099c70474b059043e2208782d2d10207,
n 51 7 [8,0,1,3,4,6,16] 0x350619ce0a0da9ce36143f1bfef06fee01af24e3ec6636d0d8cc00d78bdc7d824dda26e08081f26e081f02af8081f00d78207c77de4dc3616db8c1a2db0b41c4d0b082cd88216d37b1b3db4c2c360103e4dd11c67c42c4dea836bdb35a0ebb6a9a0bf3c13a82006bc2750035e0103e26e09d49baa0bcb8b2c175441301ffed807fe833eedb04c0fb0426900103e26e099c7137091f82c495f1092bc16123f44001af,
n 51 7 [8,142,0,1,3,2,6] 0xa47ca60fd3374c1ca330155f83000ffec9b950710070b3305803c46616db438321b6c2e0c162c7a88a16e82638704ea330155f6d8557d075db54a6d653594ea554179716582ea8802070a47dfdd060aaf86ddfb17edd1b286c17a716982c6d11c38026a82638704d2330155f6d9d27d069db24a69652594d252416b712d82d28810382638704d21b,
n 51 8 [8,0,1,3,4,2,6] 0x27382073a478cc1038d8cc20702f74197ba0724e17bfd941040ff4dfbe82081f29a05ee832f722af9370bdc081c3640e454f08e081f286ce9df135f60becd3f9fc4102f74197bb6c2f702070d903b4c2070207c52b0fc5d23ffc450207dd0261c3809d4102f76d97ba0c2f7081c13a840e026d62809d4507d1f0270f013aa204c38701328bf8205eedb2f74185ee09a40b5fc04c66fe28099c71404c049e8809f37440207,
n 51 7 [8,0,73,1,5,3,4,2] 0x1bca8397235c51b0470e60c11987a096392ee88de9c4a8f62122711837ce98de98d8c728c72b4bdc20ba837cd400ff51b532a9978c3c61938c9aa04df07d7d720df20dc9532a9978c3c61938c98111e04df13e8e03]
def nb63 : Array Node := #[n 51 7 [8,79,0,1,5,3,4,2] 0x36461ce523aae28d823b48e0cd00734a30e04bf91a237a712a3d2576c6a4605ea007fa8da9954cad00ed56327166ec8c6f4c6f4fa5e9425eed0b01d7c27502e4605c8c9532a995a01da01e4e3271030363c0ebe2602ff,
n 51 7 [8,142,0,1,5,3,2] 0x14e5e2eed1672e55d99aec148f8557d76678633758394c1dd33142c0dd0eec8606e17760b163d4450b76200e16660b00788cc0557c0dc2abebba83754a6d653594ea28148f8cc13a99aa0bcb8b2c175446d7737869b5d8de186dda3168dd1b14148f800557c6c17a716982c6d11c38026a80aaf81b9d27d76906e494d2ca4b29a450291f198269332416b712d82d28810382638704d21b,
n 51 8 [8,0,1,5,3,4,2,6] 0x4e70a33ad78d9970da071b10385ef769b40f41c28cbd3f751f4a7ee17bdda2e8eab957610386d4611ca1b005ee09ce103a6d0386c9ce081f749cf46e939e2758f88146757f440dd0eec8606e17760b69bd8d9eda616360b163d4450b749ce0a327382638704ea4ce17b81baf75dd40dc40e13a881ea536b29aca75140e1c134e754179716582ea882605193385ee06ebdd763dc0dc269028c504ce38a070e09939f9b82c049f10093c17cdd10207,
n 51 7 [33,8,0,1,3,7,2] 0x1b1d7fef97f71d700031ec8063c75c23b20005f8588d0f2431185e416d388da2d30b1b05823c475de882381c9f0018f118063d9a88c13a86c13fb0d80e4f823827508ea82f2e2cb05d510018f1184f3d94b1180393e09801c9f04704c001e08e960b21c7c4438f05a5a2002fc0063c0c7f06dc9a1b0ff70436dfee6818fda108e0818fc2d047082db134161882063f0b6a6818fda1a82063f0b52cd031fb424b,
n 51 8 [33,8,0,1,3,4,2] 0xbdd92f7618017bb25ee730bdc000bf0d8017e43bf08e1c9f286c0bdd92f71185ee0005f86c00bf698005f8393e29237e2e9207e228393ee817b88cbdd90bdc002fc13a8005f809b58a0275142473c1f77c04ea8817b88cbdd90bdc13480393e53166026000f1404c4e7e88098947d1000bf02f79cf06139da1b09ce661b09ced7427385d09ce10584e7682c273867384273b673b4273867384273b673b44e7,
n 51 7 [8,0,1,5,3,7,129,2] 0x11e48f3a790e70d847c9d708eb6e2b728300a79a063f682682d8e48e20bd38b670187a25e3f685b1a91e6a26a8d97c527eae9d42381a3ed0b43271938a591e52d4fbe4b1b2fc77d32df992c23b42d0c9c64e203,
n 51 7 [81,8,0,1,5,3,7,2] 0x1bca83847c9d708eeb7306682682d8e48e2266f88d80c3d1673fb42d8d48f35003faa37508e068fb42d0c9c64e2964794b86e364f992c23b42d0c9c64e20323c91e47a7685a10b068bc224f068bc224f4b,
n 51 6 [8,0,161,1,5,7,2] 0x1dc86bb7306682d0bc97705f4c5da0b08473f708e5047e8717c03ef6a353af9ad5f6afad0b4216cb54238893ebe675f3e757dabeb42d0858c93ef308e27e603,
n 51 7 [8,0,1,5,7,2,16] 0x3f71b0478b197000063e8d163ae0063db46d0847068c2d0470018f1d700c7d18efbda75cd0d862c10db5161608f1183fa208e1643cf0b0018f3ae431b8fa1859d705b4e2368b4c2c371342c20b3620826d608e09d411c0063c75c031e3cf51d704ea1b04e8c360025f82750aa0bcb8b2c17544134b04704cfb823800c78eb84f3c79d2c75c0fdc1320e1b0012fc134b092c164c3f88987e0b4b440005f,
n 51 7 [8,0,1,5,3,7,2,158] 0x321b3af3639c16cf0553ceb84745b4134ebfd9a09a0b42d10590c16882d10b682e226ad9d4eb9e7a9d7fd59ba8470347da16842e2171611792d593e9675cf3a5f7725cdf992c23b42d085c42e203,
n 51 8 [8,0,1,5,3,7,2] 0xc78ebd1cdb2734f9b1d70063d90063c75c1fb90fbc75c018f6419700063d76063f21dfb346454f5d818fdacd1b436063f0a6e8c21b031fb53607ee08e7ee518f0818fda08e00c788c951e86c928fd0c4600c7b2a3699cc7e21b39e7c5a6a30d81fb92cbe27ee08e1fb8001f7a8cd018fc10063d9131f8f88c4c8f5ec8031e235189801fc3f713a89d5461b03f70473f713068f87ee0133a8cd018fc10224f0365f13cb0580d178031ec898ecbc46267bcf64018f11807ee2696269003f70473f7134b0fdc0267519a031f8226960b0365f1303f782c068bc0197,
n 51 7 [8,0,161,1,5,3,4,2] 0xde541fb91aee8d90f3fadcc19a33341685e4bb82c6db382fa62ed05848cfdf265c45c6ca5efd9ce01f7b51ab9e6a007fa8dd5f6afad0b4216cb5409be0fafae5cf2e64d5f6afad0b42163ee0ae04df13e8e03,
n 51 7 [8,95,0,1,5,3,4,2] 0x6c8c39ca4635c51b047691ed9a3334a30e04bf9182c6cd9dc5ca16d0586a4605ea007fa8da9954cad0b4216cbab2e64736373636ec5942d0b516bab5d40b9181723254caa65685a10b1f7eb0308b3c0ebe2602ff,
n 51 8 [8,0,1,5,3,4,2,16] 0xfdc6c00be373665d36005f9b1b32e1b3979b734d9cb8005ee07ef16fde2c7ee005f7ee43ef8b0db68da19ce0d185a9ce17b9cd7bd19157dae6686cce6c661b6cd9a90e18b0521da8b0b30e785c471de88ed7e2165f7f0b0bddcc86547f430b7305b4dec6cf6d30b0d87ef168902fe2168b89a161059b104136b136b04ea2750bdce6bdc79ea73000be13a8005f0fdd1609d5160025f82750aa0bcb8b2c175441376e26edc133ee265617b9cd7b8f38f73984d203f74582641d160025f827bdc10eff82c5f7f10befc161dff440005f,
n 51 9 [8,0,1,5,3,4,2] 0x5eec3032f36c32f764bdce6fde2d93be7c59ccbdd901970d8cb9de7c23bf7286cbdd7739d18fec9d13cd25ebb9ced64065d3632e1b9ced4d9fbbb39c22a10fc2ece768a5ee2337b7a1b2741f431197bb2032e1b19769832e7ee2a127e2e9d03e229fbba9ce69cffc2c14047859a9ce097bb22673bf1189972bd92f71180cb8f1bea0cb9fb94ecdac5136b299fb8a0133899737cd4e70403ebc01d7c4f2c16009be5eec89910fc4626907f64bdc4632e3c6f481fb94ecca61e289a423ca67ee2804ce2690bf3539c113e8e0b0075f13017f82c0137c0197,
n 51 7 [24,0,1,5,3,15,4,10] 0x36488f0c8f0d6d2b69294c54823ba134148db999a3328c3c5268a56e20b2c58bb42d880b7e91b48ed18be263b2a995a16864e327102abd23696405d92a995a16864e3271417]
def nb64 : Array Node := #[n 51 7 [24,9,0,1,5,3,4,10] 0xd9237d55ba97984d0526dcd05b149a295b8f178f5a16c405bf48da46eafb57d685a1938c9c48dcc8dcd6d2b6915a16842cdd0f1913cec046f48da46eafb57d685a1938c9c60bb202f9,
n 51 8 [24,0,1,5,3,4,10] 0x263619bf488c134866fc6c4613398004c460cdf92c5d5ec6484c96013037000988c19bf0d8d87ccc90986c6c3ed242eaf742cc2e8d87da284c46001339804c90996c19bf242eaf14543f17454ff1142eaf741660accd0d87c103dc019bf24261b09920cdf86c2eaf298b30133b1404c3b82026760832278462f8099da207b80337e484c36132419bf0d8099e71404f22809dd8202790404c0ba202794400f7,
n 51 6 [0,5,69,3,4,108,2] 0x2c8f2169c873ad92165c8d715562a5e71c91a299c2d14b6789518b6e5b601af859a93bff9a5187040c7606a8580db3a4065147028f80e2d01a27,
n 51 7 [30,0,5,69,3,4,2,10] 0x4636486d369294c5c8d7152f37b099ef205dec0d0f1b494f71689cd227cdd9a93bff9a5187040793b82e91b48da9954c760eef6d44ed44e781f05a35bc2f205c2d6c17d285a2d05a2710e0b3b,
n 51 7 [0,240,5,69,3,4,2,10] 0x736ce49b3a6d25298b91ae2a5e713c2f8d6bd1c817452b712a31689cd227cdd9a44e69461c11f4782f205c1695b05954c2d26d05a275727705d2d9d2d9d4caa63b0778b513b513858870b3b,
n 51 6 [233,94,0,1,5,3,2] 0x2e435db9bb34a30e17902e0be942da1644f51daa5532b4cdaab2ea23c925532b4cda4bd85a40c9a8de40b8d823946c1699a2161ba8527eb69ee9,
n 51 7 [233,0,1,5,3,4,2,10] 0x8cf15e4f674a6d25298b91ae2a5e66668cf37668ccd28c3bd82cf7902e0b3d82fa50b68591380f27705d33691d954cad3369985bd85bd8270988be40be4b65632b182d33442dec3b9d8773b,
n 51 7 [0,1,5,69,3,4,10,14] 0x11e458fe4e1cd87394c6294c531940be40be50be1a17c398f3731e6cb1658b6803b4039a01da00e69461c10bc8170b42e0bc30b9b2b05f4a168b42d13e4ed05c0600878d7bc765531d83b8ec03b403858870b3b,
n 51 7 [94,0,1,5,69,3,4,2] 0x1bce18d97235c51b04702f902f91b3c578dbd72c5962db9bb3401cd28c38217902e0b1b6ce0be942d1685a27a8eea007f546d4caa6ab2d500ed5597511e70c9532a9944eeb89917680768070b15a35bc06775,
n 51 8 [0,1,5,69,3,4,2,10] 0x598d9d87c6d3d9c91e47a46dd9c617ca6c8e9f36964a56553d8e532b532ec71479e2f28b1e72e4525b1a4c64b01589958985645dd630bb385c05c7bb2f5cb678df242b7ae4c6714ad16562c674580796e01da25cd96ed00e12ed5d92df0baedb9343601d200e1b6a4d7496e56eb450073e02b0b06f3c2b3c5f8379e1602e21f210e02e1790596c8e5e4856169058a56e958a16e80001cf92dc0185eccecc2e7649003c36559f24ec360ac52b299d9476130ee0e8f077099d83a3c76687700e0ee69d8071d82c02b087,
n 51 6 [0,1,5,3,124,10,14] 0x5b0e749ff92b791cf36a0e55b08e294dd17a11982e304ccde8250b3d85bd82dec2cf60be942d2b82c2b67682e030043c955e3b2a9978c3c610b7b0b7b,
n 51 7 [0,1,5,3,4,124,2,10] 0x1191762e7894be23817c8171172de875bc9543d6c9294c5c8d7745756c11c2e30730608cc11987a095ec167bc817059ec167b05f4a1695c16101e4ee0b9d8ed3caa7e3b22eb63b2a9978c3c610b7b0b7b,
n 51 6 [0,1,5,3,4,665,2] 0x1923c91a72a0e5b2e46b8aab152f30e506d718291b7e9461c2f246882d13d82d10b4ae0b8d47750357a3a6a66ea65147e30f1842e2171,
n 51 7 [0,1,5,695,3,4,2] 0x1242f3794d90ba5928f3c5e5163ce5c8a4b63498c96524835ec8163c46064f65927e2332e4845d283e49972d801cf8a039f55907142bb01bfe938f5d872086ccd2330d84933742505d3314220e7f197a3dc650278462cf0b11887c84388c2f20b2dbda4f65b0b482c58f51142dd88705e16da7f0585b9f16c27a200e16105803c41cb64ec8c76ce588cec9cb1b6592761b0039f14073e53cb2b2c103f3be8e3b00c7f2fa3b2dc61dc20eee3cb08ec179716582ced1,
n 51 6 [12,0,5,3,43,10,14] 0x2db675b6ce4ad858e70b0323cab611c529ba28584660b8c24ae161e8255b6ceb6d9c060087858ecaa65e30f1856db38d385d7e39ded12f4bd69ec59bf7b,
n 51 7 [12,0,5,3,4,43,2,10] 0x118ac1701c2f205c2db396cd9f234ff5b24a5317235dd142cab608e1718394192b8582330f41280f27705c2c43858edb3adb67532a9978c3c617b0f4bcf7902ef68adb671a72f4bd69ec3d2f7b]
def nb65 : Array Node := #[n 51 6 [12,0,5,3,4,108,2] 0x591e42d390e75b242cb91ae2aac54bcc394185b8c148dbb1704a063b03542c06d9d20328a38f6fc0618e48d10b934527ce5458bb5102703,
n 51 7 [30,12,0,5,3,4,2,10] 0x4636486d369294c5c8d7152f30b8c1cc18291b7e82501e4ee0ba46d236a65532f1878c2f61e3f9ef205dec1a1e7b497a5eb4f61e3fbda02fc16765f0bc8170b5b05f4a1695c16110e0b3b0b4b70b,
n 51 7 [12,0,240,5,3,4,2,10] 0x1cdb3926ce9b494a62e46b8a97985c60e60c148dbb1704a652f05e40b82d2b60b2a985a5705855c9dc174b674b67532a9978c3c610b10e1677100c7d1c817452b712a2c5da88063e88063f1,
n 51 6 [12,0,5,3,4,314,2] 0x2c8f2169c8191e5b2e46b8aab152f30e50616e305236ec5c12818ec06a80d5019451c7b7e030c7246885c9a27b895162ed440c028f,
n 51 7 [12,149,0,5,3,4,2] 0x92179bca6c85d2c9479e2f28b1e72e4525b1a4c64b29215d80dff37a7aec3904d9ccd2333670926662e128262e66281b276463b640c8c064e5b676592066ce01e3e283c7ca606565b8c0c20371e58216c88723087642c8c1648565fff242cb601e3e283c7d5616289771858416e312e08871d8001bd3d96af788e3944b6f693d96c03c7c58b17445078f98b8fa3c1e3ed88516581e3e1637b2e2032b0483e20b,
n 51 7 [12,149,0,5,3,4,2,10] 0x8db3926ce9b494a62e46b8a97985c60e60c148dbb1704a03c9dc174b674b67532a9978c3c61301782c0be416b690596ac2f8c2c95cec1621e21637a3902e8a56e25458bb510b1be293,
n 51 7 [12,0,1,5,3,4,10,14] 0x23c8b1fc9c39b0e7298c5298a63284660b8c11987a0942f205c2d0b82f0c2e6c69fe0be942d2b858727682e030043c663e3b2a9978c3c610b10e167605f205f285f0d0be1bd79b2a87cd97a5e9b10f8fc4bef3b,
n 51 7 [94,12,0,1,5,3,4,2] 0xde70c6cb91ae28d8238730608cc3d04a17902e0b1b6ce0be942d2b8586a3ba801fd51b532a9978c3c610b65d40be40be5eb88b8d97a5e9a8e5d72ea23ce192a65532f1878c2162b3b2f80ceea9d4f22e26c80f,
n 51 8 [12,0,1,5,3,4,2,10] 0x16636768f1b4e8724715e91b687169f29b21bfcda59280e7caa60b7f2980e7d4ca0b7f1479e2f28b1e72e4525b1a4c64b292196e1e312ee396fc6112e0aec96f69d761c821b3348cc36124cdd094174cc5409f959d9bc2c24de0b2b0b40b7824de1602e21f210e02e1790596c8ede49147cb6164801cfba039f140000e7c0169eccecb4e7648fffc3654ff24ec360073e280e7ca67651db8c3b841ddc67611d82c48f79582cec21c8b80e7d377e031f09378063e039f018f8039f169d9b4e02e3dd97ae5b0073e6eff2dbd726338a039f74073e2c67765b80e7da025b80c9e039f032780c7cec031f01cf80c7c0c9e3b,
n 51 7 [85,0,1,5,3,4,2,10] 0x118d921b4da4a5317279c5319426839833526dcd28c3c5268e40ba27b896262ed0b6203c9dc1748da46d4caa65685a1938c9c413cf72ae22f902f92dba563699b4cc1717b47bf9d9573b,
n 51 7 [0,1,5,3,15,4,10,14] 0x23c89a3c9c39b0e702f902f942f8685f0debcd95cd94c6294c53195d68cc134119b4ccd199461e27b452689ee20b2c58bb42d8e4ed05c0600878d2fc76369f2ae3b2a995a16864e3271,
n 51 7 [94,0,1,5,3,15,4,2] 0x1bce180be40be74c6f4c6cb93ce28d823badcc19a336999a3328c3c7205d11bd3882cb162ed0b6351dd400fea8dd596a954cad0b4327193888f3864898272ae45d4caa65685a1938c9c406775,
n 51 8 [0,1,5,3,15,4,2,10] 0x153fa8723c8155e3676df1b4fa7246d7e91b7a70a1f29b23e7cd80ac4cac4c2b22eeb0a1d950e02e3dd97ae5b3b579215bd724b19caa641ca719d4ca20e143b2a1c79cb91496c693192c0afa50193c34616e77368da16770a1d950ebb6e4d0d99a4661b69200e7c02b4b7686384a086380ae4c1aef0ae20d77850eca870178e512dbda4f65b8920119c57123380073e15c4100287153f9d8a1cec91fef86c94be49d8d8ec2601581d1e2338b19ca67651d9a1dc20ee69d84769300ad1,
n 51 6 [9,0,1,5,7,10,14] 0x47e6268f27cdd55f5be781c1342d05b1f30187a2938f1747ad0b63e67682e03abed5f5a16864e327108e63f3633ae4837918bfa2b42d08598c9bcf63,
n 51 6 [94,9,0,1,5,7,2] 0x3b90d76e60cd05b1c8178f1747ad0b6351dd6afb57d685a1938c9c423e40b847d3e8ad0b421608f5cba88f3e757dabeb42d0c9c64e206f3af984713f3,
n 51 7 [9,0,1,5,4,7,2,10] 0x23eaaddc86b918fde76dfcf2347ff324268398334137cd81e29347205e3c5d1ec7cc030f685b101e4ee0bd5f6afbe63b3ff31d85a1938c9c58c45df31e40bb1918bfa284731f9b42d08598c45df63]
def nb66 : Array Node := #[n 51 7 [9,0,1,5,3,4,10,14] 0x47913479387361cfdc8d77556ecd8d1ffad1982682333416c4f68a4d13dc78bc7ad0b6393b417018021e36ef1df6afad0b43271938817c817ca17c342f86f5e6cae6c5685a10b0f8fc4bef3b,
n 51 7 [94,9,0,1,5,3,4,2] 0xde70c6fb91aee8d918ffadcc19a333416c7205d11bd38f178f5a16c6a3ba801fd51babed5f5a16864e327102f902f9d31bd31b15a168417975cba88f3864d5f6afad0b4327193880ceeae26f3ee262f7f,
n 51 8 [9,0,1,5,3,4,2,10] 0x543ec9c8f202378d9dbfc6d36dc91d47a46d6dc327ca6c921f36967b19fb5641d5719eafa41dd1e78bca2c79fb9749646722df92fa4868c2da6e6d1b42a6e193b2c9d76dc9a1b3348cc36d49ae862c1740572603a7857101d3c327659380bc72896ded27b2dc492338ae2467000e7c2b8820064e2a1f3b1939d923e5f0d94d3c93b0d88ceec67559df4766877083b9a7611da4c02b442b018f80e9e1591701d3c327659380b8f765eb96c8b9215bd7245650327ba001cf8572dc104670ac063e3b0ac0c9e3b,
n 51 7 [137,0,1,5,3,4,2,10] 0x8c6cb61b4c75b294c5c8d7156c11c2e3073060ad8d87a095ec167bc817058d9a705f4a1695c16101e4ee0bad8dad8da9954cbc61e3085bd85bd91709c4702f902f9256c6cbd2f4d45ec2d1c1e133b,
n 51 7 [0,1,5,3,43,10,14] 0xcb96c73e987396ccbb4c7b96e6f29b2d8130e7004cae839479d8d6cc63ce55b14e5d4c7394ce5c0afa54d8acbd4db5a666b63369b56c1a30802639c14c76cd9a98e14db5d094175a2813c9ecb604c39c013618f5c17bfc57be9ec52f7fbaf668d3fc10adec1132d9de98ecb626d302e704c247f826769b05628267651d9a1dc20ee69d82166fc247f826767b,
n 51 7 [0,1,5,3,4,666,2] 0x3c3f0176db7b2de4f0170025dec84bbc469f41d6f21b09ebd6c70fe5b238bc6c3bbf29ce2f28b39972295954c8394cad4ca20e0469eb6632b08e52d80977b212ef5db720a23b44b9aa3084bb43666b6330db56cd742505d68a025dec84bbc05e2c8013800469e1b00fb8b1ea229f77626901c2b88209d93b731db209ce6004e00977811a786c469e5b3b0d82b14133b28ecd0ee107734ec1002704ced1,
n 51 8 [0,1,5,3,4,43,2,10] 0x264602b004cad1f3e173b2b9c05c7bb3a6f5f4d6ccb96debade98cb85cecae77ae4aff0564eeb6032794aca009c771479e2f28b1e72b22be9519c565ea3387aeb6632b08e52d868c20099ab85cecae75db7209dcfc2015a5bb5a666b63369b56cd742505d0158026073785cecae70177b6400f5cadec7ae772f15efa7b14ee5eebd9a451f042b7b04017384cec5ce0983ebf04cec0e8f0f5da6f5cb676d305628267651d9a1dc20ee69d820f4bc1f5f826767b,
n 51 7 [0,1,5,315,3,4,2,10] 0x8c6c90da6d25298b91ae2a5e609cf0be35af117c817c8da4b65632b1917362bb73766a46cd28c382f60b3de40b82d2d9c17d285c4167b05bd80f27705d23691b532a98ec1dc760ee3b7b0b7b,
n 51 7 [0,1,5,3,102,4,2,10] 0x118d921b4da413a3d3cefbe22f902f94b496ca5317279c54a595d09a0e60cd48db999a3328c3c5268e40ba293e70b44783e5898bb42d880f27705d23691d8d0bcb83e3b2a995a16864e3271,
n 51 5 [0,667,3,4,108,2] 0x177c85a721ce69c90b30f91ae30e16b10f1874bcdb94185b8cd49b73516818ec0d50b01b67480cc3d581b4071,
n 51 5 [0,5,3,4,108,792] 0x17149a627ce69c90b16262eab3174bcdb14185b8cd49b73416818ec0d50b01b67480d8bd581b4061,
n 51 6 [0,668,5,3,4,108,2] 0x5df2169c8739a7242d8be46b98baacc5d2f36e50616e33526dcd05b1ca3cbd10b934527ce545a8e4f6818ec0d50b01b67480d8bd581b406103882703,
n 51 6 [757,0,5,3,4,108,2] 0x2ef90b4e439cd392165c9e7142c3e3e2a4030f6e50616e33526dcd28c3818ec0d50b01b67480ca28ed0186393ce88b3a294b8b1745a1440c051f,
n 51 7 [0,1,5,3,4,108,2] 0x4f5ec8163c46064f640115fe53610df1ce9c86c866f48e1fc923a3c6c3bbf28f3c5e5163ce002720eab0037ca41c525b1a4c64b2920457ec88afd76002712ee351b44b9a1b3348cc36d49ae84a0bad1408afd9115f88e2c8021be059d169bda4f6d38928f1f163d4454b67bb135017e09e07cd88206c9d918ed90323018207e77d1c76018f81ba38086f86c21be48186c015c130328ecd03080cd3b0400027,
n 51 8 [30,0,1,5,3,4,2,10] 0x4c8f2030f8dbd71b499725eba46c65c277ca6debcda5902b80270dc51e78bca2c79cb91496c693192ca4845c01345709dd94eebb6e4d0d99a4661b6a4d742505d68af656f60098117e13bb29dc05ded90f5cadec7ae777f15efa7b14eefeebd9a476f048e5e6bd82009dc26762770f5c36f5c93b0d802b8267651d9a1dc20ee69d820f1fc4fd7826045dc19e0098117e13bb29dc05c7bb20158a1173ca78b19dd96e680e7c13bb79b2dc11eb8117032780263b,
n 51 7 [0,1,5,670,3,4,2,10] 0x1b8d921b4da4a5317235c54bcc839e12ffc0be40be56d2b69532a996239a4bff6e6ecd48d9a5eb41882d1c81705a56c16885c416882e203c9dc1748da46d4caa63b0771d83b8ee2171]
def nb67 : Array Node := #[n 51 7 [0,1,5,3,671,4,2,10] 0x731b24369b48b3fc675e46bf23a7f205f2b695b4857298c33d4f279ca694b5314268398335236e6668cc16c5268e40ba295b885a2031f5344619ed0b62ae4ee0ba46d23b1a179707cec15d4c7616864e3271,
n 51 8 [0,240,1,5,3,4,2,10] 0x1373c831de131b488d3d21348d88d3c6c03b7d909cda5902b802630cf1479e2f28b1e72e4525b1a4c64b292117004c97fe100edf641dbebb6e4d0d99a4661b6a4d742505d68b12b880063e01dbec83b7c05e3944b6f693d96e248c33c58f5114619eec4d40b78278bf3620805602e064fc80c9e02e00992265b7ae4c6729845d467e538ce2cb734073e0a793cd96e08031f0000edf099d80edf3b244c362649d86c015c133b28ecd0ee107734ec10063e17d3c00063e17d3c0031f,
n 51 7 [0,1,5,3,4,314,2] 0x4f5ecb3e7c46a29f64a49e234b0e6f29b61a590275b4ba39479e2f28b1e700139075595d594838a4b63498c965240e03d91c07aec004e25dc6baed12e685399a46614ed49ae84a0bad140e03d91c0788e394450bf7b030f9ec3e7f0021be4807dc58f5114fbbb134bffe08571040d93b231db20646030757ebd1d5094bc0fa380c9acdaa481cd80ca6d653594c0caa9a061019b50400027,
n 51 7 [149,0,1,5,3,4,53,2] 0x2ef37791bca171b24b91ae2ba298ca679bb33346cccdbf4bd2c724689ed11b3672c4c5e26644e063b033b018ed960329476580f2feb80e3923c91929bd75c289f1b14e37565ab2897519982d53b03,
n 51 8 [149,0,1,5,3,4,2] 0x1bfd901bfc85c0006ff6406ff1e7006ff0437c96056c64b0567949001bfd901bfd760dff6b2086f86c1bfe6649b63ccc360dff6920567ba0dff08a2b741bfed14006ff6406ff118037f815bd920571240acf142b8857102b3dd02b3b3782057104006ff1180dfec8037f821be489e586c4f2c90437c3602b14565302b3c5037fcd22e06089819a06ff82058de0001ebe00dfe0001ebe086f92056a30f2410df2d8159eab158a2b558159e281bfee302ba37181bfe681300382f00006ff,
n 51 7 [0,1,5,672,3,4,2,10] 0x118d921b4da4a5317235c54bcc835e037ff205f205d2b695be97a588ee306fff1e60dc691b7e97a53620b47205c1695b05a217105a20b880f27705d23691b532a994067e3b0327f183b8ee2171,
n 51 8 [149,0,1,5,3,4,2,10] 0x13230705e131b48437d21348d8437c6c01bfd909cda592959401305678a3cf179458f3972292d8d2632594908b80260dff08037fb206ff5db72686ccd2330db526ba1282eb45004cae200dfec81bfc05e3944b6f693d96e2482b3c58f5114159eec4d409f8215c4100037f84cec037f9d92261b1324ec360ac504ceca3b343b841dcd3b0416378c7ff04ced1018f95863bc382f0f7641d1e02e064f640132d8992f5cb719d5656295aae338b2ddc615a8bbdc72dcd004c760006ff,
n 51 6 [0,1,5,3,4,10,150] 0x8f3d1d2d30d923650c77556ea5e66c182e305236fd08c382c5dc1b90c2bada469c63f46390c244f93b41701a46d23757dabef1878c762b3b,
n 51 7 [0,83,1,5,3,4,2,10] 0x4636486d369eaaddc8d7752f30b8c1cc18291b7e822b218edfc0be45dd6d234e31fa31c86122722e018f8edfc7be4db3f9d34e9a4518fd34683e10580f27705d23691babed5f78c3c63b158ec0c9e031f3b,
n 51 6 [0,1,5,54,7,10,14] 0x11a59b6bc94b7557d4b637982a9e75d8c5ecd84023f05c61e8461cd0b4b7ce882e216885b182c860b8a59da0b80eafb563b07763e30f1842e2171,
n 51 6 [94,0,1,5,54,7,2] 0x1dc9e7e847cdd84717aa2df0e6ec3d08c39a1792ee0b442c061e0b2182e351dd6afb57da8470347f8c3c610b885c44794babed5f7cc9611f8c3c610b885c40c975,
n 51 7 [0,1,5,54,4,7,2,10] 0x47d55bb93cfd284f92c005e9791c37a592c61331e6ed8c5ecb74b637985c60e6ec3d08c384023f09b105a392ee0b4416967cec60b2182e203c9dc17abed5f52c6a7e963b07763e30f1842e2171,
n 51 7 [0,1,5,3,4,167,2,10] 0x11aeb84c45f37791b0a70da638d93d55bb93cfd2ba36f30b8c1cdd85a08cc3d08c3c4168e45dd0c16431b6ce0b442e20b880f27705cec1dc763629c6eafb57de30f1842e2171,
n 51 6 [205,94,0,1,5,3,2] 0x77279fa1cdd87a11870bc97705a217105c6a3b57b57de30f1842e21710e7c93dabef1878c21710b8819351bcdd8d8bd1b342666ce161bab853c36976e9,
n 51 7 [205,0,1,5,3,4,2,10] 0x119b6fc90017a5369eaaddc9e774c7d0b8c1cdd82330f4230f105a392ee0b49a705a217105c40793b82e99b48efb57de30f1842e217188f3dcab88be6ef21b17ac6684cc2dec2dec3b9d8773b,
n 51 7 [0,1,5,3,54,4,10,14] 0x8f22c7f270e6c39eef377972f86e5f0e63cdcc79bee4f3baab766c70dfd14260e0b8c130709bd09870b3da20b44f6430590d10b882e393b417018021e368f1d83b8efb57de30f1842e2171]
def nb68 : Array Node := #[n 51 7 [94,0,1,5,3,54,4,2] 0x1bce1aef37791b36df8dbd7ee4f3ba36509fe8a1cdd8260e137a130e1792ee0b1b6ce430590d10b882e351dd400fea8dd4d6af6afbc61e3085c42e223ce192260037917abed5f78c3c610b885c406775,
n 51 8 [0,1,5,3,54,4,2,10] 0x166366def1b4800bc91ca7a46c002f1b5f29b2877cda5922ea313eb09801bddb917758daeced75d8f765eb86cda3e48dfbc36f5c9ec67ed590755c67abe9077479e43e521c79fb97496467254f92fa4825b865b878c4bb8e5bf1844b82bb25bed75d872086d83a4c1c361240233825bc4ae21626ef059585c426ef0b01743c90c05c2f20b2dbda4f65b0b240073e0b2b0b4336e790c31e3d4431c2dd12dc20b2b0b88200daf66766d73b24adfe1b24b79276363b0987770e0ee133b22e76233bb19d5677d1db8c3b841ddc67611d82c515f9582ced1,
n 51 7 [0,1,5,3,53,7,2,10] 0x463614e1bc9e71ba325a674bcdda592372dd8c2663c9e763152d8de6661319e6eccc6ccc6dcd607008fe20b4725dc16885c41710b442e20b880f27705c538d8a71b4b0771db1898ec1dccc2e2171,
n 51 7 [91,0,1,5,3,4,53,2] 0x5de6ef23698e364972e62ba298ca679bb33346cccdbf4bd285e4bba20b446db382d10b882e2d63b6b3b358ec6c538d8237cd656b077330b883388f2e63e2f5d70117c6c538da984b99fd9985c42e2033b6b,
n 51 8 [0,1,5,3,4,53,2,10] 0x1323c8333e26a3004c99c6676733aec7bb236f5c6c539970a77ae29c6c65c667ca63bd798e36c825b94dbfe5004fab8a3cf179458f395916719dd1bf7f4a8ce1eb8d98ca27ec650d99cb733004c4b8cd764b7ccebb336401eb825b99bac1ca60ee998b136c7c40130753c2c05d0f2430170bca25710b01cf82cac2c0b31b3db4c2c6c162c7a88a16ec401c2ccc1600f11980667099d999c0e1c133b133b0f5c36f5c29cec6c76532cc133b144b71982676663b058a2af04ced1,
n 51 8 [152,0,1,5,3,4,2] 0x179d95e7a3a0e00bcecaf38f38bce167792c3d7ec64947e61ebf2932dc2bb12dd79d7612dc21b096e661b096e66e84b70ba25b82f3b2bce02e2f38022ea32d8028dd518a0f5fba096e0a5b803896e0bce06e25b8bce0a30da8c900518aa32983d7e2825b8296e260625b86be783717898182c1b87c179d76025b859de4a8c36a3242cef0d83d7e53518aa32983d7e28013a331d7a4c28cad2711c24de0b12dc005e7,
n 51 8 [152,0,1,5,3,4,2,10] 0x4c1b86e1f098da459de909a46c59de362f3b2139b0117004c3d7e28f3c5e5163ce5c8a4b63498c96002696e0aec96f79d761c821b3348cc36124cdd094174cc508b804c022f92180b85e4165b7b49ecb6169058b1ea2285bb10070b082c01e20805e7099d979cec9130d899276363b29845c133b144b704133b08ec161b8bc133b4496e05e75d92dc0130d8992f5c3719ca61170133f19c50098099f2b0595a4c073e0b25b8f707704b7,
n 51 6 [82,1,5,3,7,10,14] 0x12d56ac786d2f350087873a5b1bcdaeac4e2b4660b42dda09a0b42d2df3a2160ce16882d10b682e391da5818082bda16842e2171,
n 51 7 [82,1,5,3,4,7,2,10] 0x11aa262ae016fc805bf3525d874bc9453d2c36d75c4e63c805bd8c54b63f30b42ddb9833413466682d88583385e4bb82d105a5be705a216d05c40793b41703d3e082bda16842e2171,
n 51 6 [0,1,5,3,4,10,343] 0x23cf474a6c3648d94c6eaadd4bcda00e09a0a4db9a0b5117742e1600cf85a4d382fa62ed058727682e0348da46eafb57d685a10b430b3b,
n 51 7 [0,236,1,5,3,4,2,10] 0x8c6c90da6d3d55bb91aeea5e61341cc19a936e6822b058cc3c2f25dc16934e0be98bb416122e018f8cc3c7be4dc7f92d81dfd22b1f403b403b5101e4ee0ba46d23757dabeb42d085a1858ec0c9e031f3b,
n 51 7 [121,0,1,5,3,4,2,10] 0x8c6c29c3698e37d55bb93cee8dbcfecdacedca0c375f1b682cdfd6c4168e4bb82c6db382d10b682e203c9dc1714e3629c6eafb57d683b8ee217122e132ae79f279f24a58d8ac7d0621710b70e133b,
n 51 7 [0,1,5,3,7,10,14] 0x1972584c8c0f5c7b92e6f29b258131d7004fec73813c98c9603dfd8c75c0136181ebb5766696335db52c15180263aed4c70cd8298ed4d807bfb182386f0b4c61602ef6967b0170b4b4485c2ceb82c85e23ae16561719b44ae217360b31c468fe898c07bfc4d0b082cd882264b098ec961382e05ae099453d36099da6c03dfcc6099db18ecd0ee107734ec23b0588dbf04ced1,
n 51 7 [94,0,1,5,3,7,2] 0x9e7b2018f1e700031ec8063c79c23b23d700031ec8063d76dc9a1b0d9821b6d9b40513c2382509f0b411c2c05d0f2430170bc82da711b45a616360b0478918fd10470289f1342c20b3620d593bc31db356182750d826761b0144f04704ea11d5343b841dcda85505e5c5960baa20031ec309e7b296c300a2792d3dc00a2782382641c11d2cda304134b092c167dd104d2d140cf8ed2ea4b1d868bd5,
n 51 7 [239,0,1,5,3,4,2] 0x2bd90057b0c00057b200af39972292d8c6cc64b286c002bd90057aedb934366696330db52cd742505d68a1602e8792180b85e416d37b1b3db4c2c6c162c7a88a16ec4d0b082cd883564edcc76cd4e6764ba8daa4b3b0d80a278a055d5343b841dcda85505e5c5960baa20015e730057b26e4f7300bbc2ba7a386c0ab84b9b75c1fb344b82330f0582788ac162f7f44533e3b1ef50f71d87d3d5,
n 51 7 [239,0,1,5,3,4,7,2] 0x73cb9e52f23ae1b63cb9b18a96c7e6dcc19a09a33341685e4bb82d105a5be705a216d05c6a3ba9daa3b54766b54216e17106711e5cc05778205f685a10b885c406775]
def nb69 : Array Node := #[n 51 8 [0,1,5,3,4,7,2,10] 0x26479029bc4d479e508f004d4616bb2b5c79c04cdf1e9665c96f5d2c7ae16bb2b5deb91fbd2d90467638cec600988385aecad71e7636401eb82338546009ab385aecad75db7269b9fda196e08dfbc2d4b70f5d2c66513f33692c4676304953e1698e2571004c0bff0b01743c90c05c2f20b2b0b891744ae2166e6f0b0f5d2cf656f9c2d2c16638916fd131919e268584166c41005ae133b16b8266e5f1319c782676263b2584c8f5ef5c963d7119cc6099db18ecd0ee107734ec23b058520f04ced1,
n 51 7 [91,0,1,5,326,3,4,2] 0x4e475cb97315208f973cb9a52d297d2f4adcc19a936e697ad042f25dc16934e0b442e20b441716b1db5a46d23608df3595ac766b07735c419c0df2e691b48daac25da006f04ff85c42e2033b6b,
n 51 7 [0,1,5,3,4,327,2] 0x5de730177b2a3ef39a5873794db0d2c815c00177b202ef399722805bec66f5f318187e51e278a0aef2b1a4c60aef63292005dec80bbd76dc8288ed12e6aeb8425da14e66919853b526ba1282eb450b01743c90c05c2f2881385b77fc163ef128f7c2cb6f693d96c2d20b163d4450b76268584166c41ab276e63b66a730ab8002bbcec9acdaa49da6c02bbc502aea9a1dc20ee6d42a82f2e2cb05d51,
n 51 7 [91,0,1,5,3,4,327,2] 0x32e79734a6d21b2e5cc5318a632b730609a0a4db9a51870bc97744168a4d382d10b682e2d63b6b187f9ae33a4d63b3595a10b70b8833e5cf2e65207a415ca3ff685a10b885c553b6b,
n 51 8 [91,0,1,5,3,4,2] 0x54ec9539cb80153b254e7308ce5258467632588ce054ec953aec13fed6415af0d827fccc936ff9986c13fed24119c54677413fed140a9d92a70170a9c15af2d8577b24adecb60ad79208ceea338a2338001cf95859a04ff82054e732a7642a7056bc9136b0d89b5920ad786c119c5467136b119c09ff348b877044c3b9a04ff821323e102fe2b05840d781539cca9d90a9c15af242b9423c36a43f5217920ad786c3b70027fcd0af460ab9fe8cd027fc10ae329f058ad11582c2b81d3d1119c002a7,
n 51 7 [0,674,1,5,3,4,2,10] 0x731b24369b495562e46b8a97984d073066a4db9a530e046f92ee0b49a705f4a16d0585a91e057f16e7a913c7be4e39f9d34e9a4a65e80768076a2ae4ee0ba46d237565ab2b42d085a1858ec0c9e031f3b,
n 51 7 [0,1,5,326,3,4,2,10] 0x371b24369b495562e4f38a9047522f809ffc9e7c9e74a5a52fa529c473413fedcc19a936e697ad0620b4725dc16934e0b442e20b4417101e4ee0ba46d237565ab280cfc76098f683b8ee2171,
n 51 8 [91,0,1,5,3,4,2,10] 0x9b9881af098da42b5e909a46c2b5e36153b2139b4b2013233854ecaa71e72e4525b1a4c64b292117004c13fe10a9d954ebb6e4d0d99a4661b6a4d742505d68b12b8802615d101743c90c05c2f20b2dbda4f65b0b482c58f51142dd89a161059b104015384cec54e7648986c4c93b0d88ce28267651d9a1dc20ee69d84760b102fe099da246701538f3aa7640130d8992004d2dcd08ba91fcd96e0a91bc165689582c1171d802a7,
n 51 8 [0,1,5,3,4,10,14] 0x1eb8264601eb801ee136183d79b6187ae013644fcf1e70099cb8004d8607ae9b3d723f7b18004d913f3d76013a308004d8607ae9b3d74c7189fb53607bfba313f08a50ef0ba313f68a013644fcf01700990b8004d8607ae9b3d7257fbd87ae07bf8a490f8ba47cf88a07bfba189f9a437f0b048e9e1668627e084d904cec3d704e0b81ee007ae9b04ca93e1eb80995d7c50133b1403870133b0412fbc0da7c04ced1,
n 51 8 [94,0,1,5,3,4,2] 0x5eec97bb0c00bdd92f71e70bdc0f5c367ae6f8f08e144f286c0bdd92f75d8433dac81eb8433cccf5c3610cf68433da0a27ba10cf08a6def0ba10cf68a05eec97b80b85ee07ae1b3d76987ae0a278a76ff8ba76df88a0a27ba08679a768f0b04ec3e1668219e0817bb0cbdd90bdc0f5c3609d43d70136b1404ea28070e0275042923c38d7c04ea8817bb0cbdd90bdc04f701328478a02641c5013a30404c4b82026568809822fd10f5c002f7,
n 51 9 [0,1,5,3,4,2,10] 0xf71bbf8f7230064f131b50a78dbd748cb89a4945e97ae3632e01eec87b9c9be6c0f750af9542de58cea620e132227a9c672883807bb21ee3ce07b9eb92e33b1925e4f6325c67292a17f0a887c32dda12e132357b65b8425c03dd90f75dcb76b27ae1b96e6649c8fccc372dda4a33bb2dc229c8bc2ecb768ad64f8a6afe20063e13276785a927e20197807bb21ee02e07b9eb96ce41ef649c7fdecb67ae4a338a71ef8ba71df88a8ceea5b9a870f0b05151e166a5b820001ee377f3b03dcf5c9132e5786c4cc79e49eb86d19ca6898f41d78a267f7f29a338a96e69773c3b82261dcd4b70400c7c03a3c4d057e0b0064f,
n 51 8 [0,1,5,577,3,4,2] 0x1adc46d6ec3006b711b5b9cc6b7223bc96389f632499c96389f29200003ed6ebb0001f02674d933924477a6c389f29a8c501320e28007dabb0001f6b75d80007da1b0001f2670d80007dae80007f8dd0001f099c01add76d6e231adc099c92672d8028dd518a1c4fba1309dfc0026225780003ee30007cd0001f06b711b5baec6b702670d9339200a31404c0c50000000099c315fc284fc04ced1,
n 51 8 [0,1,5,3,676,4,2] 0xd1c4668ec300347119a39cc3470bb3c90986c26485d9e1b0347119a39cc2cba992c5970992c5970edc00d1c4668e06e3a6f688c2ecf0d8e9bccc90986c02746660013097059729acbaac74ded2981a39ccd1c46001324265b009835be0013069bc165d56b2e53165c0014fcac2cd0e9bc10347119a38f3868e176792130d84c90bb3c362cb868e000b2e26d61a38b2e0261dc10136b04283fc281fc04dad1,
n 51 7 [0,1,5,3,15,4,213,2] 0x18646ca48f0d21b23c323c356ef84d6695b4948dcc5298a94b2bad23db04d05236e6668cca30f1732345268a56e20b2c58bb42d8d47750354775337ab2d52a995a16864e3271,
n 51 7 [9,0,1,5,3,4,213,2] 0x18646ca48f0d21be91d577556ea5e6d23db04d0526dcd05b1732345268a56e3c5e3d685b1a8eea06a8eea66f57dabeb42d0c9c64e246e646e656134d37ada56d22b42d082f2eb975,
n 51 8 [0,1,5,3,4,213,2] 0xadc4656ec3002b7118009ee0056e232b739856e2cc002620e0d4e4b5392c755e5240adc4656e06e3a9f688c01f7c002612e0d4e4b538538ea7da48755ee85985d1d4fb4502b73995b88c02618c78004c4e8f06a725a9cb63538755e29ca7e2e9ca3e228755ee82cc1599a1d4f82056e2304cec2b71a9c2b7001a9c13a856e353809b58a027514001f7c04ea0867b785067809d51]
def nb70 : Array Node := #[n 51 8 [24,0,1,5,69,3,4,2] 0x258736469b61a446539c591a2ce65231496c693192ca48c2e73c2e231ee731664857a9c9b2e295a2cac5b2e8b681b8001fc2e06ed23343601d200e1b6a4d74000f95bad140053f0b118877308711859cc59921585a416295ba56285ba0000a7e0007c617b33b30b9d93661bb324ec360ac52b299d9476130ee0d5f077099d8357c76687700e0ee69d8071d82c02b08796f6790b9791bb393661bb327b386c158a56530561300ac0d5f0001f007000f9a25c01c2e5e0b0a678870533c16172f0870617,
n 51 8 [24,12,0,1,5,3,4,2] 0x961cd91a6d8691194e716468b39948c525b1a4c64b29210370003f69c0dc246086ccd2330d84933742505d33142c4621dcc21c4616731664d996c2c90053f740a7e2800029f8b4f66765a73b26cc376649d86c014fc5029f94ceca3b71877083bb8cec23b05899ef2b059d8438b4e06f69c463dc0df5396c029fd996f539365c5029fba053f16cbba001f029fb400007c058f029f8163c28de760a37814fc28de058f1dcb7b3c845bc8da1c9b30dd993a1c3600a7e2814fca60b7f140007c1000fb8c4b82116f0582d3c438169e0b08b7843969c0029f80b1e053f09845bc058f,
n 51 7 [24,85,0,1,5,3,4,2] 0x491a83948dcc53195a47b66a4db9a51878b991a27b896262ed0b6205bf3b2348da46d4caa65685a1938c9c48f0c8f0cb6e958da66d3305c5ed417e7655ced948da46d4caa65685a1938c9c406268d5f2ae31ff,
n 51 8 [24,0,1,5,3,15,4,2] 0x961cd91a6d86028761a87118f761ea72d9cafc90af539214388d439cca46292d8d26325815f4050e2350e06ed2334366691986da48053f00ac001f686384a0863b450a1ce6a1c4717344b6f693d96e248059715c4b2e0029f857104287153f9d8a1cec91fbf86cacde49d8d8ec2601581abe2cb8b65ca67651d9a1dc20ee69d84769300ad150e2a7fc82abc8de9c91d6f86ce51e4fa70d9584c02b0357c59716cb94c838b9dcd038f83466e7704155e930317c4062f4982abd10287,
n 51 7 [24,9,0,1,5,4,7,2] 0x3a46aafe6463ae4b48f6cd04df36078b991c78ba3d8f98061ed0b6205bf3b23abed5f7cc67dfe63b0b43271938b1b991b1918bfa284731f9b42d08598cb0af6366afb57df31907f9db7685a1938c9c40c1e3f631363,
n 51 8 [24,9,0,1,5,3,4,2] 0x258736469b61a447d39c591a2ce7d237496597290f92fa4864e2364e06ed2334366691986da935d0c582eb5161939cd9388e2e6896ded27b2dc492cb8ae25970014fc2b8821938a87cec64e7648fcfc3657ff24ec362cbbb65d5677d1d9a1dc20ee69d84769300ad10c9ce6c9c463dce7a9cb645c90af53922b28163dd0014fc2b000f820b2e15851bc76158163c76c9c543f9023791adb923a5f0d9ca7c9b6e1b165ddb2eab20eed3734083e0d19b4dc10237a4c1cbf10397d26046f44193808de1300ac058f,
n 51 8 [24,0,1,5,3,4,43,2] 0x5ce735ce23017388d73b0c1593bad80b1e539c591a2ce65118afa55971597ab2e353ad98cac2394b617388d7381bb48c1b308056000fb5a666b63369b56cd742505d68a1739cd7388dece600d4e56f66a741af8af7d3d8a835f74598215bd822e7099d8b9c130e59e099d81abe353b4f5396ceda60ac504ceca3b343b841dcd3b045047872cf04cecf613c82b7c4609805606af8d4ed3d4e5b32ed305628271dc56ae6a6709339ad5c104c1a9e7b04c15be7b02e7,
n 51 7 [24,0,1,5,3,102,4,2] 0x491d0711e191e1a5a4b65237315296575a47b66a46dcccd199461e2e6468a4f9c2d11e0f96262ed0b6205bf3b2348da476564f50878ecaa65685a1938c9c5948da46c4ca8be55cce5ea65532b42d0c9c64e203,
n 51 8 [24,30,0,1,5,3,4,2] 0x4b0e6c8d36c3488ca738b23459cca46292d8d2632594909dc469dc0dda46686ccd2330db526ba1282eb4509dce69dc46f6731a9cadecd4e7abf15efa7b14f57ee8b306ccd7b044ee133b13b8d4e1bd4e49d86c015c133b28ecd0ee107734ec1144de289fc133b3d84ee734ee231ee7300ac508ba1bfc5b2ee8007cd029f836668007c1353811702c780263b09e40d4e1bd4e49970d802b8270dc58ae6a6709339b15c104c135e7b04c0c3e7b027704c8b80b1e098187c058f,
n 51 7 [24,0,83,1,5,3,4,2] 0x9230e7e91d57752f309183705236fd08c39190dcd6d234e31fa31c86122706e460dc8f4d3a691463f4d1a0f841605bf3b2348da46eafb57de30f18ec563b02c7851bced948da46eafb57de30f184503e2b1f8503e058f13e8e03,
n 51 8 [24,0,1,5,3,54,4,2] 0x4b0e6c8d36c3036b88f6b81b8f7118b326cc37a9c9e9ce4391a439cfa46e92cb2f664be920000f840dc000fed7037091821b60e93070d84900b2e0000f8588d0dcc86230b730596ded27b2d85920053f059585a19c37c8618f1ea218e16e8000f841656171046d7b33b36b9d93661bb324ec6c76130ee07df077099d9173b165ddb2eab3be8edc61dc20eee33b08ec162897cac16768cb7b3c8707c8c002f26cc37664800bc3622af09807fc07df003784cb3165ddb2eab20ee8000f82001f7189704383e0b0c6fc418df058707d106d7,
n 51 7 [24,0,236,1,5,3,4,2] 0x248d41fa4755dd4bcda47b66a4db9a0b42c860b49a705f4c5da0b0a172342e465b03bfa4563e80768076a205bf3b2348da46eafb57d685a10b430b1d8163c28de76ca46d23757dabeb42d085a1858571e058f13e8e03,
n 51 8 [24,0,1,5,3,4,7,2] 0xb5c46b5ce602d711ad761a588cb2e02d711ad739b188c035382cb85ae235ae06ed2336cda1000f8366168003e35392d6666d258b2ec60d985a630b11a1b990c4616e60b2b0b891744ae216702f0b1a9d2cf656f9c2d2c166389487d131965e268584166c4116b84cec5ae09966099d898ec96131f8fea7259a9c5973182676c63b343b841dcd3b08ec16103bc133b44279053788c132cc13fb135192c263b2fd4e4b3538b2e6304c8398eb39a99c24ce6d670414de0b03f7c407ef05829bd102d7,
n 51 9 [24,0,1,5,3,4,2] 0x3dc461eec3000f71187b9cc0f76a725d976324b09ec64bb2e52403dc461ee06e001f688da9c36001f3326cccc36001f692b2ee8007c229c17c2e8007da2807b9cc3dc4607bb5396d16bef649c13decb6d4e4acb8a893f8ba62bf88ab2ee8003e69b07c2c136b7859a000f8201ee377f3b03dda9c91339df86c4cd5de4b5386d65ca7665dbf144cfebe5359714001f36cc3b82261dcd0007c10146f00d5f13379f82c0163c3dc6eff906a7244c887e1b1350c792d4e1b59729d9941bc513511794d65c50007cdb34ce089a88fcd0007c113e8e0b00d5f13017f82c0163c00f7,
n 51 8 [730,0,1,5,3,4,2] 0x1b8f6187f7e6d904c738371ec8371e730fafc5b213398371ec83fbe4b0fafb192132587d7ca48313dabb00c4f09aec0189ed0d80313c0386c0189ed740189fc6e80627804d90988c0026484cb60fef920faf8a5726e95c98a0fafba00627b8c0c4f340313c1b8f64133b04cec1b8f1183fbe4827504ea0fef86c04dac5013a8a006278038189e680062784c1f8015778371e2309b213118371ec83fbe1b0992130d83fbe483ebe2813758a0faf94c0313c0000abbc00313c013030a20f,
n 51 8 [0,5,69,3,15,4,2] 0x79bd86707f9b6456c3079bd9079bc462b645623079bd90519205616483cde731b1c56730d8e52586c763258057d0079bc462b645623079bd902b7b240ae248d8e33b800d8e15c46771b1f3bb57633b8ad7619dda1b0cee01c3633b8000014b8ad8e62e014b800ac462b641e6f11828c36a324707f0d8ac16002b08706c715b1ca602b49800ad1067700767734677]
def nb71 : Array Node := #[n 51 8 [9,0,5,69,3,4,2] 0x1bef619c23e6d915b0c1bef641bef3986c78b3986c7e92c6c728fcc6c706fbc462b64562306fbd902b7b240ae248363a2db1dd1b1e9bb57629b8ad7614dda1b0a6e01c3614ddae8a6ed8ee8052e002b118ad906fbc460a30da8c91c23c360d8eeb63aac056930015a20a6e00ea6e68a6e0df788c56c8ac460df7b20a3240ac2c90aca00000014b81585aa05621d5,
n 51 8 [0,5,69,3,4,43,2] 0xf6788c56c8ac460f67b20f67b0c76715b0c0568ae00f679cc4cff16c85635c1ecf642be899fca0b0aca267fe82c1d9cb6ece5611c4cfe52d83d9e2315b22b1183d9ec8ece1ab8003b395bd86ae3b384cfe2856f62b14267f45b576aec35715aec0560b06aed05835769b3835744e6ce0d5dae86ae2b74357001ef001588c56c80ac16002b08707673677672d8ece02b14565301589d400567b035722735734357,
n 51 8 [30,0,5,69,3,4,2] 0x15df6187679b6182bbec82bbe731cafc5b25716730577d9076725d9c96395f2920aef88c75851bdb20ece4bb386c7670e57c52b7b4595bd8a1cafa2e2bb57622b8a308aed0d845744e1b08aed7445728cc388ae0091e00aefb366762323979db20aef88c1d9c36ece48028c55194c14627500519ec115c89d15cd115c15df118758871182bbec82b0051baa31414609ef8022b913a2b9a22bacc061d616030a2ff,
n 51 8 [0,1,69,3,54,4,2] 0x75fd864d9f9b6456c30015b22b5d83afec89b3e1b5192a30d89b3e483afe730d8f21ce61b1cc392c6c75192c6c7025c01d7f118ad91588c1d7f640ad839205612400002970ac2d8e30e36383afe2315b22b1183afec828c902b0b2400000a5dd6c71871b1c009701588c56c83afe2305186d464828cd005180383638c3b63aac056e30015821449e002b087,
n 51 7 [187,0,1,3,4,6] 0x7da4731e3669f636398f49a56539815f4e62a6f29a1cc792c0ad8c9600ac01f6c83ec902b0b242a6f1456e8ac507d9a00fb00707d86df648731e1b0158a2b29854de2850e7800ac8600009e030b81581a3c902b83242a6f142b26e2b142a6f000fc617000004f02b83540af6d5,
n 51 8 [0,1,69,3,4,2,6] 0x4b81469192f8d9a518d8c97d26830bb6d85e8e8381594aca057d2b30e23cf29a0c2edb0aeab8c2e192f92c0ad8c9623cf29230b874e0030b85652ef6176d8c2e192f96d464815a072423cf14568b158a11e7a2c158028ca5c185d76c2edb185c1464815859211e78a2b745628479ee812e0a334014600e0c2edb6175d8c2e0a30da8c90c97c3602b14565301589d400560127868df800ac035f,
n 51 8 [0,1,5,3,669,4,2] 0x3b1ec326b7cdb22b6183b1ec83b1e2315b2006f76e230763d9135bcb6a3240accb920ec79cc363c873986c7292c363b192c02b8b0ceed5d8cee2b5d8677686c33b8070d8cee0014b86770ba33b83b1e2315b22b1183b1ec815bd9205616480014bba33b8d8e0cee0b3b9a33b80ac462b641d8f11828c36a3244d6f0d8ac4ea002b00bfc1b1c56c7298d8e0cee0b3b9a33b850d7800ad1,
n 51 8 [340,0,1,5,3,4,2] 0x36fb0c9abf36c8ad86036fb2036f9cc363c59cc363c592c6c728fcc6c7a6ed5d8a6e2b5d8537686c29b8070d85376d37685370d3708a6e036f88c56c8ac46036fb2056f6481585920d8e8b0ae2363829b82a6e68a6e02b118ad901b7c460a30da8c91357c360d8e8b6c731b7e271b1c14dc1537345370ae1f0015a2036f88c56c8ac46036fb226af96d464815997242b28029b8200363800a6e05626a81581e7d5,
n 51 8 [0,1,5,3,4,677,2] 0x773c462b66ebcf71183b9ec83b9ec30ecf31d8602b45700773ce61f6f8b64fbc59cc1dcf642b8b0fb79441c2b287dbe2c41c1d9cb6ece5611c3ede52db576aec35715aec056d5c20d5da1b06ae661b06aed741abb07743570773c462b6456230773d90ae200ece1b0d5c76707dbc515ba2b141f6f740d5c666ae686ae02b118ad9015899d800ac02ff07670dbb396c7670158a2b2983ede281ab8ccd5cd0d5c2befc00567b,
n 51 8 [233,0,1,5,3,4,2] 0x3c1ec30ecf36c30783d90783ce623df8b64ae2ce60f07b20ece4bb392c47be5262bb57622b8a308aed8aed08ae6715ccc22bb5d08aec1dd115c1e0f119588764ac4388c1e0f641d9c97672b7b1d9c23df14adedd2b7b1423df74115c668ae688ae0f07b36676233c6f9db20f0788c1d9d36ece48028c55194c23df14115c668ae688ae14f9e1475e2b05850cf851cf76428c7bb2002b154663518a11ef98c115c66003b38008ae14626a85181d7d5,
n 51 7 [392,0,1,5,4,2] 0x6df1180dbe42e00036f88c06df5d80417da1b0082f8070dbede60036faec0417c006f5d815bdbcc0ac2de601d3815c41001b7c46036f80b800de2305186d46f30519a00a304560b0015a20001db815b1bcc0acaf300417c102b2820589e2b44560b15a2056a6a815955,
n 51 8 [0,1,5,3,4,2,401] 0x15e40a34800ac65c185c46c2e42e015b763c589e51070aca2b10706171185755c6171c3fc96056c64b015cd7084d76aec4d76175d84d7686c26b8070d84d76ba26b8add00ae200c2ebb135c617051920561648589e28add158a1627ba01d3a6b9a26b8ac4ea002b00bfc185c46c2e02e30b828c36a32470ff0d80ac51594c2c4f14135c01d35cd135c29efc005643,
n 51 8 [187,0,1,5,3,4,2] 0x6176585d8600c2ecb0b9cc6170e83c96056c64b123f9490027b4009ed0004f617002794bbc0009ed0d80013c0386c0009ed740013c56e80027830bb215a18c2e1d0796c758158592123f8a2b74562848fee8004a78009e680027830b9cd85d9185c3a0f24f49f50d9dd7ea48741e1b0158a2b29848fe280009e00e00279a0009e11ede002b218564614f5e0573dc902b32e4848fe28ad162b14247f4580027804a7800c2e000009e05626a8158357d5,
n 51 7 [96,0,1,5,69,3,4,2] 0x2721ce5c8d7152f302f902f95b4ada4b1658b6e6ecd48a734a30e085e40b82d2b60be942d1685a27016ff206003fa406514713018fabda0300e160310e23c3c86e6d2c65632f971595700ed00ed10e1621c2d5,
n 51 8 [0,1,5,69,3,4,2,14] 0xece0030b83b394acac7b1cc656c65d8e29cbc5e1a2ce5cac31d9e6cc656c602b9ee573dc2b2ae562630bb0f0b90b8f7618ece9bece98e65d37ddc52b45958bddd16ddced00e25c01f7380768973773b4dce51b70cd4c700f3600e98ed9b35d37395bad14024f80ac43958870ac2cac1642e21f0c21c85c2d863b3a6c2b0b9b058a56e958a16e800024f9b9c0ce25e075b354791f503b303185f0c76474f3b03618ecf36a9547ea07360329b594d653032aa13030fcf80c2750fcfaa681807019b500ea82c0c4380c175087,
n 51 9 [0,1,5,69,3,4,2] 0x61761f679b64e2ff36c36176585ce7b1e2d92b8b39b0bb2ece4bd8ec64d1b192f639496171195aa47d92b261788d85d97672dd1a9dbc92b267796dd9c96c714ad2b1e8b2b268f8ad8e8b12ed5d809738b7aec04bb436025c0386c04bb5d012e715f740970a5c185c465621d92b10e2361765d9cb7d670af24ad029e5b76725b1c52b38a7ba56713f15b1dd0000a5c09761764dade762345479db2c2e2376725011f50d9a93ea4bb386db1ca689df6b14fe9ed6536c715d6a78fa80a678acaade06eb00bfc025c01c25cd025c06f3c0533c560b0172f]
def nb72 : Array Node := #[n 51 7 [0,1,5,3,4,124,2,11] 0x646c6f1d1f9333d4d9e460dc8c15cb7a1d6c8c39c9e8aea2dd15d5b047080382460dc11982330f41282c8c438067c869cbf0870aeb610fd2f403840386a035476035406a80ca28fc60354075,
n 51 7 [0,1,5,3,124,2,14] 0x3438f72dcd94b80026de014f4d8738136f28127cac6b663024f8472ad8a72f1639d1672e51cee8127fa59b14093e5ea6c2df2f099ad8cc0d7e6615b040d7e100d7e5184738298e6736334c70a6ccdd094174cc50b2dbd8573d96c2c2b82c39c43e184387385e182ca72f7b9b3d8d19e17360b15efa7b142dd7b0070b082c01dec1032dd48baa5b0322e06026de39c76550f3b031ce0329cfeb36a8667e07360329b594d653032aae303080dc750aa0b037b0182ea7b,
n 51 8 [0,1,5,3,4,124,2] 0x4dbc461473dc4609b7b209b7b0c34396a7d8609b7b200a5ca73052f1673052fd52fd052e552e51e8ff441c1a1cb6d0ea5c238f47ca5b6ae15d86ae28c1ab85ab841ab99b57683570b5708357336ae660d5ccdd06ae17435704dbc4701c43b268ef10e2304dbd91a1c357000687eb7b0d5c687029774a5c50f47dd035704d5c01c35704dbd9b33b119bbfced904dbc460a30137d4602ef813c783439f5fead0e5b1a1c0a5c52972987a3e281ab826aee30d5c266bc29c3d189e060b04e9f,
n 51 7 [0,5,3,4,43,2,147] 0xf7859ed0cd74f0006378ac862305c5ed9cf6b665cb67b6ce32e05c5e2317178033e0ac091f5b05f4f658ee29efa8ee05c5e468b00f7c5948dd00f7f4a162807bcbd0580a3fad98c03de11c00002b1187d820b33431982c28609b399ad8ccd9c25b33742505d33140ca75fcb7b6587a5e06f6030173b231d80b8188cec16068603059d90c0cb756cea96c0db380ca6d653594c0caab8c0c20371d41,
n 51 7 [30,0,5,3,4,2,147] 0x247a4f73665d367b499724019f9b234d8033e911f4f6586e29efa86e0273e468b0247c5948c525b1a4c64b2921048f84048f8056091f08091f03ec366691986c2499ba1282e998a066ed7e5bdb2c3c7f037b0180b9d918ec05c0c8c064d46d5240c6c06536b29aca606555c606101b8ea08581fbe00123e0b11a18067c86230b0067c2b00091ee8123c50b74048f80024790c061750580d0d5,
n 51 7 [0,1,3,4,147,6] 0x5a70135cfb4897fc6c13ecdb897fd20a53fda43ed6c068f12ffa506e9ca083a7e820e9fae9fa0e9cae9ca48efea0c25ff2583a76325923bca4894e001d38b4e0026b83ec97d96c25ff240e9dd3a7141f6e3007d8294e830467db608cfa0d29db60fb0dbec9097fc36074e29d394c48ef1428b3c29fbc560b0d43f,
n 51 7 [678,0,1,5,3,4,2] 0x49bf11926fd8691194e5e2c8d1672e5231496c693192ca484143e10143e07d86ccd2330d84933742505d33142c468786431185e182da6f693db4c2d20b15efa7b142dd7b0070b082c01dec1030173b231d80b819180c9a8daa4818d80ca6d653594c0caab8c0c20371d42a82c0dec060ba9ec0009ee0149bdd29378a41dd00a1f04143f75daa80f08157e431e1f82d4ffe438ae0b34878ec613e03347f8ec74fe03,
n 51 8 [0,1,5,3,4,2,147] 0x2974a762a7a428feb632e08cfa7b851fd232e0b4e235a7217169d4bf54bf414b954b949f3fd10705a711ad3a978b169c147f258297632593e7ca4cd70cd7089ae002b9ae1135d69e6b93ffc26b8436135ccc36135ccdd09ae1744d7169c4d70005a7eb43135c5a7051fcb615cbe1e4959a4fcb60a3f92052ee94b8a000014ba538207e08cf80b1e08cf8063e94e0be782d388d69c05c5a7051fc93ed7d4366fefa920a3f86c0a5c52972989f3e2826b829aee3135c2a0bc36d7c560b0a81f,
n 51 7 [12,0,5,3,43,2,14] 0x1a1c2cb621cad2000c6f1584387380c6f2aa13cac6b66316d78472ad8a72f1639d1672e51cee8b6bfa50b145b5e5e82c26ce66b6333670ad8206bf0806bf28c239c10599cd8cc1614d99ba1282e998a065bab6754b6066ce018de39c7634ff3b030e73b05818870182cec21c0ca6d653594c0caab8c0c20371d412ae5b7b6ce7b2d82daf00c6f618b8bc39ded8611ef2bcfdec2c156f15efa7b142adee81afc5b5ed7b09ed964b4f0312d3d96f603,
n 51 8 [12,0,5,3,4,43,2] 0x31bc465621d92b10e23031bd9031bd861a1c9ebec3031bd91d6006379cc003df1673000f7f403dfd000f79403de51727f4160d0e5b68700f7847172794b6d5c2bb0d5c518357082c1ab9982c1ab84d9c1ab999b3835733741ab85d0d5c0c6f66ccec46451f3b640c6f11a0382c2a17c560bb33b08706873676872d8d0e000f78a00f794c2e4f140d5c13577186ae063788c003de693f118007bc23de053f803439b386ae34385c9e2803dee803de285c9ee9ab807bda001ef7b658007bc1cdecb0695f,
n 51 8 [12,0,1,5,3,4,43,2] 0x5a71195b25623b4ecadb0cd0e56c30568aeb608b794e7179459ccb97403dfd282dfc500f797a05bf8d0eb66300f7847296c2bb1ab95aec3905ab84cc4b8cdab99844b82d3335b19b4c25b33742505d331418de232b64ac460c6f64034383ac007bdd00f78a00003de06c9d918ed90311901c02b02d3c0cb75d354b607a60329b594d653032aae303080dc7504543780ac34afae711801ef2b11ae76423de053f81a1da635732ed38ee2807bdd00f78b1ddd6ae01ef6806ae056fb2c1cde060737b2c15be03,
n 51 8 [30,12,0,5,3,4,2] 0x4e7d861a1e6d8609cfb209cf9cc0091f167304e7d9068725a1c962bdf29315c2bb115c518457086c22b9986c22b99ba115c2e88ae09cfb366762323b79db209cf88c1a1c36d0e48d0e002478a024794c2bdf14115c14577188ae09cf88c0091e5f0f118273ec834392d0e048f7b1a1c2bdf14048f74048f142bdf7515c091ed00247bdb2c0091e08bf658220f8273e230ae21d90ae21c4609cfb2d0fd6b6000247ba02478a15efba22b8000247acc061d616030441f1a1c00457,
n 51 8 [12,0,1,5,3,4,2,11] 0xaf24608b7815c02bd0e490bcd91a6c85d223eba7e9416fe2ba72f40b7f169c8d16e9e2ca46292d8d263259490cd708074e081b935ed381b848c10d99a4661b09266e84a0ba662805a7158872d38872d815c2b10e4874eeba71401d3802b805605a78180b9d918ec05c0c8c064d46d5240c6c06536b29aca606555c606101b8ea08a87f00ac21c053e027f8169c0dc9ae3dc0de4b96c74e68ef2dc9725e38ae9dd74e2bc7766bba76809ae02cfb2c20fe06083fb2c0b3e03,
n 51 8 [12,0,1,3,4,2,6] 0x12e051a4405e3609466dc405e904169d06b4f4649c5a774e5041d3f4118cf94660b4e835a774e4dc5a7080bc960e9d8c96319f29225380074e0b4e835a7037169c1464a8cb6101792074ee9d38a0a3718028c105a70375a7418b4e0a30da8c9080bc36074e29d394c319f14280bc3673c560b0838f169c1d3e1774ed005a741ad3ba727ff8b4e101796c3a75196c202f24319f14e9dd3a714319f74097074fcdd960e9c055ecb0838f,
n 51 7 [12,96,0,1,5,3,4,2] 0x4e439cb91ae2a5e61cc18291b7e8250bc81705a56c17d285a570b080b7f903001fd20328a3f18185b8580c4388f0f21b9b4b1958ca6613308870b10e16a817c817cada56d25e97a6c44fbf0757c0c3abef2e032f,
n 51 8 [12,0,1,5,3,4,2,14] 0x343800b4e0d0e5024f958c16fe63024fb19416fe29cbc5e1a2ce5cac31a1e6cc6049f632a6c3b9c26625c67b9ccc225c1dce13739461c30531cce6c6698e14d99ba1282e998a16561621c2b843958870b0ae0b21710f8610e42e16c31a1d37a1cac9ebe169b0049f74093e2800024f819943c0eb66a8e2bea0766062d3e18ec86fe7606c31a1e6d5293fd40e6c06536b29aca606555c606101b8ea154160621c060ba843957024f898093e9ee049f9ee0127c5a761da72171eec31a1d37a1c093e5a9f32e9beee28127dd024f8bdddddce049f680dce0cb7b2c605e061817b2c32de03]
def nb73 : Array Node := #[n 51 9 [12,0,1,5,3,4,2] 0x5a761e879b64d37f36c35a76569ce60a5e2ce6b4ecb4392c14bb192c16fe5244b8576025d05debb012e10d8097330d8097337404b85d025d69c47d621d934d788711ad3b2d0e5beb2eb792699f34c796da1c9029774a5c50000a5d69d9360f9d88d0e1e76cad388da1c939ffd4366a6fa92d0e1b029714a5ca605bf8a012e084bb8c0970126f00b4f461f8182c045bd69c460a5d511e235a765a1cb60a5d5d9e5b687240b7f14a5dd297140b7f7425d4bb40097052fd1d960a5c065ecb0116f,
n 51 8 [632,0,1,5,3,4,2] 0x1fbf6187ebe6d904c7383f7ec83f7e7300d6f099cc01ade5258035bd8c9600136426bb103fb5907ebc36207f3324261b103fb490035bc5035bd56207f68a013642623000992132d83f5e4801adeab035bc500d6f0028af2b0b34207f041fbf64133b04cec1fbf1183f5e4827504ea0fd786c00d6f140d6f29806b78098770404ea0815b7847ef8015b783f7e2309b2131183f7ec83f5ed30992136983f5e4806b780015b7840fe0809a9704207f341a73c0035bc01303069cf,
n 51 8 [9,0,1,5,15,4,2] 0x30fec31557cdb22b61830fec830fe2315b2158d7061fd90aabcb63ac0afa480ad915aec9d7ed642aaf0d8759986c9d7ed242970015a2c187f118ad91588c187f640adec902b89200014b815c4101588c56c830fe230aabc918dfd43630afa92155786c56ab0015ba0203bacd13afc10a89f0015a20c3f88c56c8ac460c3fb2056c648159490000a5c0aca08020e056a6a815955,
n 51 6 [0,5,15,4,53,11,16] 0x16262e31ca31caf717b88d958c36d3892e8bb82c35fdb837bef6e37a63631ca31c6600f1346cccdb9980399819451e4c0c19cec063b540ea0354075,
n 51 7 [0,5,3,15,4,53,2,11] 0x193dc5ee20dc8c1b918db4c364685c6c905c4809e46862ee8610e431bd31b894c5ca4637af1431c53195d33007199183733346cccdb998038cca31cb26060ce063b033b018ed503a80d5294754075,
n 51 6 [85,0,5,4,11,16] 0x21b8a2b8800e1e9318777ca0eef98d2524f61ddf883bbe7b4a2d0c709410c768a15180568b4366691986da48194daca6b29819554981c40693aa2064d46d5240c375340c20336a089b7c5f6ec6f6e281abcc6092f47dbbdbdba29dcf607ddedcd0def99837be6fb7337b70189aa55c07edd5,
n 51 7 [0,5,15,4,11,16] 0x3c70ae201e380ac5139fcc602b3d800ad10a1c2be80050e001e3815939bc902bf6e480ac5139fc31c0574610015a2236f86c6f3e6648debccc36379f6921d3800adedc056289cfe53015a4c0056888dbe48e87ea1b1ab7d4911b7c362b13a800adedc379f34785e0608eebc0cd0de7c1,
n 51 7 [85,0,5,3,4,2,11] 0x2bc91a293dcdc5367b4c490067e6c8d3600cf82b44b0dc5440387801a788c069e070f2737948c50387958d2630387b19490a8c02b4400d3c46034f0376919a1b3348cc36d49a18e128218ed16a9303880d275440c05cec8c7602e06460326a36a9206360329b594d653032aa68184066d410497a286f643453b9ec7b88d0c033e43118f70067c03ee28027cc602bf150d8c86688733087350ccc86031354ab80d0d5,
n 51 8 [0,5,3,15,4,2,11] 0x15e41a77c567b0015a2050e2328721700a1c3c7000a1c2b4328711850e05669ef240ad0c915a20f1ca8878e050e2328778e576f078e52583c763258057d069df15d18400568814388ca1c0dc5f3ed118567e1b17cf99924e1f330d8be7da4874e002b2181e38a78e18e02b49800ad102871194380b850e159f9249efa86ca23f5242b3f0d8ac4ea002b2181e38a78e530f1c2f9f3498de0609353c0cd0be7c1,
n 51 8 [23,0,5,3,15,4,2] 0x28764a1d860050ec9439cc2870d57cb63ac0ad0c9028764a1ce61a5ca4b0d2ec64b00afa0050ec943aec57ded64355f0d8759986c57ded240253c005643069715a5c31c57ded140a1ce650ec850e1aaf92486fa86ca1bf524355f0d8ac4ea002b21834b8ad2e53007582eb342bef042b230a8af02b7b240ae2485616034b85710a1c6970afbcd0094f02b88205726a815c55,
n 51 6 [0,1,5,184,15,4,2] 0x6f21cf57923558dbccb9bb29208fd17a3873b608cc3560999a30f1c91c4245fd3882cb13170d23c03c5ac76d629c6c538dd5b596380c51f8c216f271067,
n 51 7 [84,0,1,5,3,15,4,2] 0x3791ce23c91e74c6f4c6cb973146c11dd0e76c11984cc1199461e3923446f4e20b2c58bc4201e393b41714e3629c7645c4c76528e3b085bc9c419eef377924538d8a2bc062f1bb7907297cbca695a3c20aaf018be203,
n 51 7 [0,1,5,15,4,53,2,16] 0xc863946395cbb9b97731b2b186d31c6c974a34cf738b0d78b487458de98d8c728c719b9d1999a36666dccc01cccb13170583c6f5e89ed11bd3885a26601e206528e031d819d80c76a81d406a80d503067,
n 51 7 [0,1,5,3,4,53,2,143] 0x32bae76f660dc8c1b918db4c364685c6c9e8a4635c50c714c6533007199183733346cccdb8c728c7285a24344f688de9c4b13178998078d406a8ec0cec063b5406528ea80d503067,
n 51 7 [101,0,1,5,3,15,4,2] 0xda6c47923ce98de98d972e6298cae99e5f6366636e6600e3328c72c724688de9c41658b178998078818ec06a81d406a94a3aa03540c19d7648dcd8bdbddbdd70253ca31ca69995efdee2f71033b033b,
n 51 8 [0,1,5,3,15,4,53,2] 0xa1d766a0f64a350ec8db0e63e531d8636c833be67119d636cf11e67668c5605194b8f4e1bf4ed332e1b29cceae57ef399722f5728c720e18fd5c6394838bd5cac63663eaec61d7d28333e66bb33b94666c807a7067733cee6601c4b803e7700e6625c6618ec1ca60e18e662c446759387c471ca22b7b52e7b15c54ba2d37b1b3db4e21b00eaeeb89d5c67719e7700788cc0d93b231db2062300e3e0519a7fc7614f51b5429c0c37513a81881bc0626075081bc0ca6d653594c0c533b814666aa4c0e20349d51]
def nb74 : Array Node := #[n 51 6 [0,1,122,15,4,2,6] 0x8d2133260c49c2ab33ab83db55a56eacd30e2edc18a9047e8bcdc348f00e8c1eda295b882cb1317e308b7576e0ea9546eaf2cb1c0628f271067,
n 51 6 [74,0,1,15,4,6,16] 0x18e518749423921330ba58309984cd6d2b692c4c5e2100e8a56e20b5329475422dd2a8dd596ac419e0cb0653453a453a7ac399f26ec56f0e67e203,
n 51 7 [74,0,1,3,15,4,2,6] 0x8d2133260c49c266133db83db835b4ada4a18e2c1957fc54823bb10807460f6d14adc41658b17a845bd76e0ea9546eacb54a28f271067360f6e0f6c53a453a7ac3bcf087f9c7299fbca6a1f0ef3e203,
n 51 6 [80,0,1,15,4,6,16] 0x35c6d4942392d1b774b06d26e1aeb695b496262ede36a295b882d4ca28e91db54aa37565ab106718e518e5046d236926e59c9bc4733a78ae203,
n 51 6 [80,0,1,3,370,4,2] 0x36f0624ed83db34dbe9b4b0635c536fe62b78db1832ee89b71a705b625898b80b7f07536ea8d923b5528a3c9c419cce0f6ccc6c666dc10127b46394638ce244e03,
n 51 7 [80,0,1,3,15,4,2,6] 0x32969b7260c49da360f699d7f6e0f6e0d6d2b692b78c5832be78a904775bc6d460f6d14adc41658b1748ed576e0ea9546eacb54a28f271067076e0f6e0c6d2369eb15c4718e518e531f78ae203,
n 51 6 [85,0,1,4,6,16] 0xd0c709410c768a9318157ca02af98d25246636d0d8cd269f71630688a7dd0713413ef8571040607c900fb94daca6b2981955340c20336a0819351b549030dd52607101a4ea889b7c526ec626e281abcc7f6681f6330007dc559e89377b1370189aa55c064dd5,
n 51 7 [0,1,15,4,6,16] 0x1c700e3f071c005628353e630c0fa45fb48cc303e366fd8d8cc303e93428706a7d0601438159371980006f81595e3c902b26e48ac506a7d06143856c5c15874e0571040adec902b89200e380ac506a7ca60acaf9f535f60becd2affd410607c91c67d4363affa920c0f86c56275001589b833a7800ad1,
n 51 7 [85,0,1,3,4,2,6] 0x3b3e9198db4363349a0069f06fee0dcf24e94194118ed0c704a6801a7a0c069e05af2bc7960c502d7958d26302d7b194989a09f7c2b8820069e8301a7b6e28300dcf2403ee28ad11402d7d4d03080cda8206833bdb1da0c0f6c064d46d5240c6c06536b29aca6065552607101a4ea8fd9a07d8cc00d3d06034f6d8f741807dc5004f98c057e29733cc62b4f4477be7b1567a2241f3d99dfc0626a9570189c3d5,
n 51 7 [0,1,3,370,4,2,6] 0x2a2fd2337d86c66fb36e04fdf06feff649d2832b8780c1fcdccc3ddb625e0c25db63dd063ec9fb69a0724a012f28c7330c700978c728cc09fbd06000df1496c693192ca91427ff18e23bf0c706b3ca1597c4060f0074e04fde8313f7b6e306896ded27b2dc490001d38ad1140097d4cebf503ec6606833bdb1da0c0f6c064d46d5240c37544703238780c275043fc0ca6d653594c0caaa4c0e20349d51,
n 51 7 [0,1,3,15,4,6,14] 0x6a0ccf3b8cd06d6771438fb1992768938cc06e79576d81a3e0c068f6d9574185607d8cc0373c49c2b40e24e50837958e0cc6008f632c18a08c7686382568a008f2b1927318023d8c0afa50403e2db7b833db6e30689a0bcfc2b88201b9e24e15c449c00011e2b88008f0341d76d54181b6ea68184066d4100dcf24ea8e47ea0624f50981858bc062af5058bc0ca6d653594c0caaa4c0e20349d51,
n 51 8 [0,1,3,15,4,2,6] 0x677fb48cc1b9e366fd8d8cc1b9e9340a1d0650e533f24e00ac3a702b54678cc0a1d0650edb0a1c0ad175e4815a0724e3941038e31c1071c0a1d0650e71ca85e071ca4b038ec64b00afa0d43e0ac3a702b882050e832876d850e056f64815c4900071c2b8838e67afa9afb05f6699e7ea08143b6ca1d0614381b9e491ffea1b245fd490373c362b13a800ac024f01c71471ca60e3831f7800ad1,
n 51 6 [0,1,5,122,15,4,2] 0x491873d5dd8d755a56ead9bb15208fd17a3848e0c11986ac1333461c7e6f23452b710596262e1a478078d48d05d2a8dd5e596380c51f8c216f271067,
n 51 7 [74,0,1,5,3,15,4,2] 0x124639c47764776b695b4948dcc54823ba123830466133046651878dd91a295b882cb162f108078d48d05d2a8dd596a94a3aa10b7938833b3764629d229d228af018bc21fe41ca5e9f2b4a1c20aaf018be203,
n 51 7 [80,0,1,5,3,15,4,2] 0x139a0e02f902f95b4ada4b93ce2a411dd6e60cd48db8d83cd0277b5c6d8e40ba295b882cb162ede36c405bfcd52a8dd596a9451c91daac419c460df23691b494ebc561457946394250ed0d778ae203,
n 51 7 [0,1,5,15,4,6,16] 0x41c31c001c7e931a594966349493971b730d9cba4e63dc5aaf76aae28f75d85605194b8a3242baae482b1438e038fc50e0303e1b01c7f461b01c7e3a700ad16562c6ed11456c5c2b1d385717344b6f693d96e2480074e1580e3f0329b594d653032aa3ce06e6031e7a9cc0c9a8daa48186ea27503aae031303aaab80e3f05181c7eaa4c0e20349d51]
def nb75 : Array Node := #[n 51 8 [0,1,5,3,15,4,2,6] 0x33b851a46de9d463697a70a1eed374741c05605194b850ebb50e06e3dd7628c90ad0392538e518e41c31ce38c72883850ebb50e71ca71e5bb1496c693192c0afa00143833b8373c36677a30d99dc74e01584b838e29c70c70158e9c2b894b850ebb50e06f1bb44b6f693d96e24801c715c438e074e1599dea67bfa81467edf5576760dc76bb0306e0326a36a92061ba89d40c049e031303a8049e06536b29aca606299dc146ceeaa4c0e20349d51,
n 51 8 [33,0,1,3,15,4,2] 0x50ec943b0c00a1d928711850e2ad796c75815802fc9028764a1ce60000f292c0001ec64b00afa0050ec94388c28702b7b240ae24800000785710000f028711943b21438ab5e49207ea1b283fd49156bc362b13a800ac273f00003c50003ca60001e14c9e002b44a1f3bc18677686c33b9986c33b99e77330ceedceed0ceed0c70cee10c70cee1cee10ceedceed0cee1018677680c677,
n 51 7 [85,0,1,5,4,2,16] 0x437498e6ca9b31a4a48045f36e69b008bd273686384a0863b450034f3980d3e8caf1ed7334366691986da49f7145688a2b62e0069e7315939be2730204f2407dc0048f0ae208194daca6b298194063ce76e63b1e70373019351b549030dd4d03080cda8554981c40693aa226df162d8d16281abcc63dce716022f459cc7b8045e07dd166c8733487362ccd1688ef7cf62acf462ded16031354ab80e2d5,
n 51 8 [0,1,5,15,4,2,16] 0x20e02b143def318813d2281439cca1ce5c02870afa001438571650e730a1c0accd1e4815c59202b143def0c7071fb4502873994394e3ca85e0e3f69cc204f0d838fccc92bf79986c1c7ed242970015a2c56285710a1c2b62e050e730acaede143815bd9205712400029702b88202b143def29800ace650e3ce1438409e4902fea1b282fd490813c362b13a800ad16071f9a460f03049cbe06681c7e0852d7800ad1,
n 51 7 [581,0,1,3,4,2] 0x10bfadb0c042ff31d86284f5b41823fca7300917c87398048bca4b0047fb192c284f2daeb88c56831588d75d06010bf86c023fc284f0d80245ee811fe28091780ac462b41aeb88c0217f0d842fe5b0a13c36009178a047f94c0560b0015a202b418ac46bae830085fc3610bf96c284f0d8011fee811fe2800917802b000a7855000a7b550284f,
n 51 8 [0,1,5,3,4,129,2] 0x102f118ad93eeedc460817b20817b0c7a715b0c05686e008179cc477159cc102f642be8477292c23bb192c0056c8ad7602ba352cf800ac25c1e9cb6f4ed3142fb4b608ee2a3b8638a17da28205e2315b22b118205ec8561600f4e4b11dc7a711dc2b8a3b8a23b8000f7815c4101588c56c80ac4cec0056017f83d3b4de9cb63d3823b8a8ee5311dc001c7d466850be0833ef800ad1,
n 51 7 [0,1,5,3,4,2,618] 0x9eec6004f94fc5e28057ec652c794e716468b39948c504b7958d26304b7b1949330183da25cd3a7330970034f1180d3c0dda46686ccd2330db52686384a0863b457b0ef7e26ebf442acf7b264be22343732188e273010ef2403ee2c62d1150d17134438421cd88350981a357c062af523b3c0c05cec8c7602e06460326a36a9206360329b594d653032aa68184066d42aa4c0e20349d51,
n 51 8 [85,0,1,5,3,4,2] 0x34f6187a79b618069ec8069e73086e668f3984372c37284376386ec621b8069ebb0eb45d7aec3b3ed641e9c97a70d8767da4821b8a86e18e1d9f68a01a788c3acd3de2300d3d907a725e9cadec7a710dceb8a1b8a21b800247a8cd0767c100d3d9395f9d88ced5e76c8069e2307a70dbd3923d3821b8a86e5310dc001c7d46683b3e085257852a78ad260cffe01a788c3ad4abe2300d3d90560086e63437144370767cd0048f519a0ecf8cc7a70010dfac5f1e030eb13018eb,
n 51 7 [246,0,1,5,3,4,2] 0xd3c46034f61a446539c591a2ce652314237e563498c237ec652400d3c46034f0376919a1b3348cc36d49a18e128218ed1622343732188e273010ef2403ee2c62d1150d17134438421cd8820602e76463b0170323019351b549031b0194daca6b2981955340c20336a1552607101a4ea8801a7b0c069e2366bfb0c1db8789e28027cc602bf14debe6312e6dd719fd9a25c664e8f4477be7b1567a2061f3d8be3c0626a9570181d7d5,
n 51 8 [0,1,5,3,4,2,143] 0x1dba87c81dba947d20076e32e050e232872170a1cedcc9c00a1c4650e73078e52583c76325878e76f46660076e12e050e232870371447b446087786c511e6648db3ccc36288f692078e29e38638a23da29db815fe0050e7328711850e056f64815c4903c745850e1e38074e057104edc4ea0076e017f814388ca1c05c287043bc91dafd436372fa92087786c0f1c53c729878e14479a3cef0304689e0668511e085297800ad1,
n 51 8 [191,0,1,5,3,4,2] 0xa1d92876180143b250fa5e2c34b94961a5d8c9634b8143b250ebb17efb591133c361d6661b17efb49069715a5c31c5fbed140a1d90ad0c28702b7b240ae24834ba2c2871a5c00253c0ae208143b0ca1d90a1c44cf24fc9f50d9c6bea48899e1b069715a5ca600eb05d6685fbe084a3f800ad100edc0ae7b9205665c90697458050e17ef9a0129e05625c66143800d2e05626a8158357d5,
n 51 6 [0,1,5,176,15,4,2] 0xd918e711e186be98dbcd97329208fd17a3b48f6cd19b4ccd199461c7e6f238848bfa710596262ed0b62064705c063666e55c0d89c0ca28ed030b79303067,
n 51 7 [151,0,1,5,3,15,4,2] 0x1b231ce23c323c3d31bd31b291b98a3608eeb48f6cd19b4ccd199461e2e64688de9c41658b17685b1032382e031b3372ae032a07819451da0616f26060cec89a3c8d250e37d603179503c8394d07e5cee038fb4155e0317c55,
n 51 7 [96,0,1,5,3,15,4,2] 0x27239c05f205f2b695b497279c54a595d6e60cd48db999a3328c3c7205d14adc41658b17685b1016ff206003fa40cab80c7d5e06514768185bc98183388f0f21b9b4f9715957632b194cda66d7b8bdc55,
n 51 8 [0,1,5,3,15,4,2,14] 0x1e9c002873d380ae7b95cf70acab9589850ec350e42e3dd863d3a6c2b32e9b2f772b190731f77632883850ec350e72e5c317bb958e6cc7ddd8c0afa5065bdb46d33cee33a3336b3b850ec350f46533f6e19a98e6736334c76a6c024f8056dced0c709410c7015bd95bd85712b8850ec350e42f1618f4e9b0ae29b00eee2b89ddc0049f0ae20819a17c0ea3adf546d7f503342781850f863b23e79d81b0c7a79b549fbf5034dd426061f9f018abd41f9f0329b594d653032aa68184066d42aa4c0e20349d51,
n 51 9 [0,1,5,3,15,4,2] 0x143b0fd3cdb26bbf9b61943b250e232b5277b256536f11943b2f4e5beb527f9256541f2dbd39250e73020e696f398107292c083b192c0838f2bc83f40a1d779dd065ec9a37cd13ebbceed65e9c379dccc934479986f3bb4900a5c564d1f6e773309701071441c31f3bb4528711959a1fd92b2cf788ca1d97a72df5bd9256f65b7a72400041c795f1041c02972b389f9acee0943b262bf3b119c77ced928711bd392740fa86cb4bf525e9c36eb5287d4018bc56466f0375805fe020e288394c10767734bfbe0609723c0cd6770406bbc018bc569300aaf]
def nb76 : Array Node := #[n 51 8 [0,1,5,614,3,4,2] 0x1a4f61907fe6d915b0c1a4f641a4f3986c78b3986c7e92c6c728fcc6c70693c462b6456230693d9107fcb6a3240accb92029bb63ba14ddabb14dc56bb0a6ed0d853700e1b0a6ed745376c774029700693c462b6456230693d902b7b240ac2c906c775b1c31c0000000029701588c56c8349e2305186d464883fe1b06c775b1d5602b0abbc00562777829b803a9b9a29b86ddf800ad1,
n 51 8 [0,1,5,3,4,620,2] 0x1a8f118ad93ef3dc460d47b20d47b0c5b715b0c05686e00d479cc23bc59cc23bf63bf423bb1c7728477ec77e8477638eec6002b6456bb015d184005612e0b6e5b5b7699143da5b047731a3bba450f698c1a8f118ad91588c1a8f645b711dc0016dcadec47716dc11ddd4773188ee0003de0571040562315b202b0723c00560ed782dbb4d6dcb62db823bba8eeab11dc00107d46688a1e08526f800ad1,
n 51 7 [0,1,5,3,4,2,346] 0x76e00013e9b06a3c0004f91a6c2ebf3600013e8b00afc0004f91a2c12df17d237496c693192fa484060f689734e9c212e0013e23004f81bb48cd0d99a4661b6a4d742c60bad31c454af43028bc00013e2b2188c004f80baf9201f731c7a898d0dd89a21c210e6c41a8207e06058f018063f505f3c0c05cec8c7602e06460326a36a9206360355b5f4d6ab03eaa68184066d42aa4c0e20349d51,
n 51 7 [81,0,5,3,4,2,11] 0x2bc91a293dcdc5367b4c490067e6c8d3600cfa447d458e1b98d1ea1b8004f91a2c0e1fedfa46e92d8d26325f4902b805688004f88c013e06ed2334366691986da935d0b182eb4c754981c40693aa20602e76463b0170323019351b549031b01aadafa6b5581f55340c20336a0807dc4686019f2188c7b8033e07dc02bf0ae543e90cd10e1087350c24301841fea083f80d0d5,
n 51 7 [81,0,1,3,4,2,6] 0x11df48cc6da1b19a4d0009f837f704df9274a0d8c1eb5d058cd0009f83000fc0b5e4dfb06e92d8d26325f4989a09f7c2b8820013e83004fb6e283009bf2403ee638f5131805afa9a061019b5040d0677b63b4181ed80c9a8daa4818d80d56d7d35aac0faaa4c0e20349d51fb35d384e9cd02b8004fa0c013edb1ee8303ee015f8572f37740fbb9b80c055f500abc07cdd5,
n 51 8 [81,0,1,5,3,4,2] 0x9f6185b79b618013ec8013e73086f1673086fd2584376325886e004faec3ac7bbebb08efb5905b7256dc3611df692086e634377423bed318013e230eb1dcf88c009f6416dc95b72b7ce2db821bba86e6310dc00123d466823be08013ec9173b119173b64009f1182db86d6dc916dc10ddd43755886e00083ea33411df040bdfc2933c569301fef0027c4615ddbb215dc33e230027d905607594011df340123d466823be080a322fd1c0605efe45c065e0301fef,
n 51 6 [0,1,5,53,7,2,98] 0x19eb4dd45f411d8de6460dfcfaf38bc0e00ec0e460df03f7038db9a0b6344871e2e8f63e6018787afe01e3501aa3b01f4b1fcc063b01e079303067,
n 51 7 [0,1,5,3,4,53,2,98] 0x195d71582b91837231b6986c8d0b8d93d45ba8bec5ba8b1b2aa7f4cc01c66460dcccd1b3336fd307330b21a24344f688de9c78ba3d8998078d406a8ec0cec063b5407d58ea80d503067,
n 51 7 [0,1,5,4,7,2,98] 0x2cbfa638b0ae7a2cc7d35f7ba42f16468b217e88fccc60158cb809d788c275e42fe62303c70a8c02b31809d788c275e06ed2335d0c582eb51602ebfe6332aa7e076bce26343057bc0002fe2b2188c09d78571742b437405d7de615c7cd134438421cd88353797c0d8c0622efd4c60602e76463b017032301aaebd555607d01bcea488f55e605d7ea68184066d42aa4c0e20349d51,
n 51 7 [405,0,1,5,3,4,2] 0x4f88c013ec3488fa72f16468b397e91ba4b63498c97d240027c46009f0376919a1b3348cc36d49ae858c175a63888d0f0c86238b0c05d7c900fb98e3d44c686ec4d10e108736208180b9d918ec05c0c8c064d46d5240c6c06ab6be9ad5607d54d03080cda8554981c40693aa20004f700004f80afd163ecf744b9b75c1fb344b820a2f21800027cd21e03184faa68ff018e9fd5,
n 51 8 [0,1,5,3,4,2,98] 0xedc56a6af4800ac65c0c9c4664e42e019383c78b2870032711993bc78b078fd2583c7360792c057461001584b819388cc9c0dc4d9ed1182ebe1b136799926bff330d89b3da481e3a2cf1dd1367b516193878e001938568664e230c9c0adec902b892078ee85710f1c03a702b8822b040fc00560be7819388cc9c05c32705d7c93f3fd436719fa920baf86c0f1dd3c755878e13679a5ecf0304dbbe06684d9e08529f800ad1,
n 51 7 [135,0,1,5,4,7,2] 0x74e7179459cc000bfb2017f008bfcd934b80017f6402febb6e4d743160bad4580b87f98cfaf03b5e6002fec8ad0e2c8571742b437405c3de615c7cd134438421cd88206c9db98ed9037301aaebd555607d01bcea307f55e605c3ea68184066d42aa4c0e20349d5109d782cbc8c005c3cc60b2f280170ff33182cbd8ccbbcd8cd52e1297358c10af782cbc2d8e2630182ffea05ff80d8d5,
n 51 8 [135,0,1,5,3,4,2] 0x32764c9d860064ec9939cc34bf4961a5c797e4b1a5c0c9d93275d8cbbdac82e1e1b0eb330d8cbbda4834ba2da5dd1977b516064ec85686193815bd920571241a5dd0ae234b8004a7815c41032739993b219382e1e48e3bea1b1be7d4905c3c360d2eeb4baac6970101dd66865de08171f800ad132776e4600b8796c3b702b32e4b4bbb728065de683b752e683b7065fbb70b076fd1c060edc065e03063ff,
n 51 6 [9,0,5,53,7,2,11] 0x197178ba46f6fe710187bcc8c1bf9f5e7163d7f0076072306f81fb81c6dcd9303067031d80fa58fe6031d80f038598c86c7a7d142398fcc03e070717c0ea075,
n 51 7 [9,0,5,3,4,53,2,11] 0x193dc5ee20dc8c1b918db4c364685c6c97178ba46f6f16ea2c6c799fd33007199183733346cccdbf4c1cce4c0c19c0c760676031daa03eac7540750591a18bba184390c6f4c6c500e6601ccc0ea075,
n 51 7 [9,0,5,4,7,2,11] 0xaf2468f5100afedd2178b234590bf447e67b00ad10017f11805fc85fcc46078e15180568800bf88c02fe06ed2335d0c582eb5160445fe6331e67e076bcea9303880d275440c05cec8c7602e06460355d7aaaac0fa0379d4665eabcc1117d4d03080cda8215ef03f3d8e263118ac8623002fe011178560088bde615a1bcd8cd10e1087358c26301932bea265780d8d5]
def nb77 : Array Node := #[n 51 8 [9,0,5,3,4,2,11] 0x2bc817078acf6002b440c9c4664e42e019383c78b443c7032711993bc7f6e0f1fa4b078e544f2580ae8c2002b440c9c4664e06e303f688c222f0d8c0fccc92a1f9986c607ed240f1d1678ee80ad26002b440c9c4664e02e1938445e4922bea1b2967d49088bc36078ee9e3aac3c70c0fcd258f81824dcf0334303f042b0b00c9c2b4332711864e0563b9f240ad0c90aca05c1e01d3815a182056107f540ad0d5,
n 51 7 [23,9,0,5,4,7,2] 0x74e7179459cc000bfb2017f008bfcd934b80017f6402febb6e4d743160bad4580cc7f98cfaf03b5e606c9db98ed9037301aaebd555607d01bcea388f55e60663ea68184066d410017f645686c6c80331e1580198f7985686f36334438421cd63098c06572fa8ae5e03635456471642b8ba15fdba0331ef30ae3e689aa5c252e6c42880e4ea9301c6a898c8390c0017f,
n 51 8 [23,9,0,5,3,4,2] 0xc9d93276180193b264e730d2fd25869724a792c697032764c9d76316f6b20cc786c3accc36316f6920d2e8b6977462ded4581939ccc9d90c9c198f24a6bf50d94afea48331e1b069775a5d5634b8080eeb34316f040c9d90ad0c3270663cb63ac0ad0c90aca0a01e00129e05686081583b3d502b43542b230500f02b7b240ae24834bba15c46970c5bcd0094f02b88205726a815c550c9c00697,
n 51 6 [9,84,0,1,5,7,2] 0x7721ae1cb6fa11b78e48e3c5d1ec4201e393b417abed58ec216f271067f3cddf9d5f6afa695a3de60f9fc40611f24611f4fa28470838be1608e76015f047f32bf3,
n 51 7 [9,84,0,1,5,3,4,2] 0x6f21cfdc8d7746c9f5fd0e76c11987a099c724688de9c78bc7b108078e4ed05c538d8a71babed58ec216f271067bbcdde4914e3757dabe9a568f0811bc0e5f880c8f2479d31bd31b14038403842c221f1137c221f023795f47,
n 51 6 [101,9,0,1,5,7,2] 0x3b90d7c0f97df7038dbc72471e2e8f43d7f00f1031d80fa58e879f01e07930306763c91b1e9f4500f81c1c5f0581d40eabbebce2cdc0ef388061e06f33b04763f3,
n 51 7 [9,0,1,5,53,7,2] 0x1d39c5e51673eb3e6bb2b9fb251f9b241dd00033fe075d8067f28f03b346ee078b60774033f82dbc446758f33c4716451f51698a315bdf99ec571798033fb03819fc01e2c0e06c9d918ed9032301aaebd555606e80107c06f33b27d79d8067f028f03aa9303880d275458c46759553c46c6c99769b1f4c6d31462b028de600cfec0e067f007636070eae63018b43ea168780d8d5,
n 51 7 [101,9,0,1,5,3,4,2] 0x1b4d8df7235dd1b2b9ff4cf2fb1b331b7e98399c724688de9c78bc7b13300f1031d80d501f563aa03540c19c8f2479d31bd31b140399807330581d40eabb246e6fb17d8b34cc677ef717b8819d819d8bdbc56094f,
n 51 8 [9,0,1,5,3,4,53,2] 0x64ebb3787b251b27646d8731f298ec31b6414dfa738bca2ce7d662fabc5f483bbd5fb1620fdeafd3abdb7eae567fe86ccd7653728ccd900b6e0a6e66eb078b30774cd171119d6543f11c7288aded4b9ec57152e8b4dec6cf6d3886ceaeeb89d5c53719d3700788cc0d93b231db206230083e0519b0bc7614f51b5429c0c6c06ab6be9ad5606e94dc0a333552607101a4ea8e67119d66bff11e67668c5605194b8b6e1bb6ed30eb2814dc674dc01c4b8cc3ab8333e030ea7d41d4f018667d5,
n 51 7 [466,0,1,3,4,2,6] 0x5337a4663610d8cd20813ffc1bfbfd9274a0ca0f4cdd04a33027ff83000fc025e4dcb06292d8d26325949880c1e074e009ffd0627ff6dc60d12dbda4f65b8920025fd4450025f571818406e3a8206833bdb1da0c0f6c064d46d5240c6c06536b29aca6065552607101a4ea8a47fc060fe6e10f76d897830976d8f741a0769815feda681c90d6785718e01d3b9b80c055f500abc07cdd5,
n 51 7 [9,74,0,1,3,4,2,6] 0x469099930624e174cfb064ddd4bce2100e8c1eda295b8f178f6a116f5db83aa551babed5f64e20ce6c1edc1ed8a748a74d5f6afa3b1f2997e20300e100e1db83db835b4ada4505e5d72c08af1d8f95f37,
n 51 7 [9,80,0,1,3,4,2,6] 0x652d36e4c1893f1badec1937752f36f1b5183db452b71e2f1ea476abb70754aa3757dabec9c419c1db83db831b48da7b57dab131f8ae2036f1b78f6e0f6e0d6d2b691417975cba8733c4c7e5602af,
n 51 6 [9,0,1,7,6,14] 0xd4199f98cd06d79f5e6055f830157de63ec1eb5d07ecd8b6defccf6db8f9a2682f3f0ae208571742b3ec0de75db55e606dba9a061019b5040d575eaaab0376a9303880d27544abb6d8fccc6db2aef36334179f856c6080137e15a07740011e63019583ea2b0780d8d5,
n 51 7 [9,0,1,4,7,2,6] 0x33f8fb07ad741fb34005fe0c003ffb26fd41f98cc04dfbef03f99a002fe8300bf826fc7a1fe68301c789a3a70ae20800bfa0c02fedb8a0c2b8ba1581f6f30ae2f3a9a061019b5040d0677b63b4181ed80d575eaaab03e80de751d87aaf30137f54981c40693aa2c668e9c2b6304005fd0613af6db1a0c009bf0ac004dfbcc2b40ef3038e630195ebea2bd780d8d5,
n 51 7 [9,141,0,1,4,2,6] 0x272ff33071b086cc1fcc10159f837f7fb24e02b1d38571040567d06159f6dc60d12dbdf99ecb7179d5c606101b8ea081a0cef6c768303db01bcea36abcc0c3754981c40693aa20071c272f000fd060acfba1bfb79fd86faf31d38057174075755580faa8563a70aca080acfa0cc67edb2c18a5b63f33196caf3038e280d4ea53019550ac74e1595d,
n 51 7 [9,0,1,3,4,6,14] 0x6a0cce9b8cd06d5371938fb1992768938cc04dff420dfd001fc18007e008f26e3ec1eb5d040047f4011fd0011e09bf00478f43fa24f16dbdc19edb718344d05e7e15c41009bf1270ae224e0023c5710011e0683aedaa83036dd4d03080cda820137e49d51a77d40c9380d56d7d35aac0faaa4c0e20349d512aedb0347c180d1edb2ae830ac0fb04026fc49c2b40e24e2b28000478201e03138fd4271f018403d5]
def nb78 : Array Node := #[n 51 8 [9,0,1,3,4,2,6] 0xa6ff6919826fc6cdfb1b19826fd268193a0cc9c7e9e49c32738e6c4f040e3f41071c0c9d0664e71c9b81c7e92c0e38fc3c9600ac3a702b882064e833276d864e056f64815c49071c2b8838e6c3fa9afb05f669753ea08193b6cc9d061938137e49587ea1b294fd49026fc36038ee8e3aac1c70263f0015a20ac3a702b1f7782064e833276d864e0563ddf240ad03921594001c702b0157aa057cdd5,
n 51 7 [9,74,0,1,5,3,4,2] 0x9230e7e91d57752f3091c182330f41338dd91a295b8f178f62100f1a91a0ba551babed5aa10b7938833b3764629d229d357dabeb4c9c2046f0397e20323bb23bb5b4ada4500e100e105e5d72c08af023795f47,
n 51 7 [9,80,0,1,5,3,4,2] 0x4e541fb91aeea5e6dcc19a936e6b8db1c817452b71e2f1eb78db1016ff354aa3757dabe923b55883388c1be46d2369ed5f6ac264ed03a78ae20302f902f95b4ada456f1b78c17975cba8733c0e9e56032f,
n 51 7 [9,141,0,1,5,4,2] 0x3cce5e6eed3672fe6bb0aec13978567d761730436c1fccc1c3617980acfaec2b3e06f1bb44b6f7e67b2dc5e604e5e08571040d76760dc76bb0306e0379d46d5798186eae303080dc750aa9303880d27547abb8b7345aefae6e86e8de7461bebcc1397800567c74e015c5d01d5d55603eaa02b3ebb319f81b96ec52db1f998cb6579813978215941038e280d4ea53019550ac74e1595d,
n 51 8 [9,0,1,5,3,4,2,6] 0x5370a348dadba8c6d2b6e193dda6e8e838519aebfa41dd38fd0e3864f768b38f55fb76e92c38ea3f3e9200c9c14dc137e1b29bd186ca6e0e3a2ce3ba02b1d385712970c9d76c9c0de376896ded27b2dc490e38ae21c703a70aca6f5362fd40a333c7aabb3b06e3b5d81837019351b549031b01aadafa6b5581ba537051a9baa9303880d275442b028ca5c3275db270371eebb146485681c915979bba074e1594dc0e3b9b80c055f500abc07cdd5,
n 51 7 [33,9,0,1,4,7,2] 0x3a73001fe4003f3980017f6402fe0117f9b20003c000bfb2017f11c590ae2e857f6e8111fbcc2b8bcc0d93b231db206460355d7aaaac0fa0379d475deabcc111fd52607101a4ea8800bfb213af11b1b20111f8560088fde615802fde60000f3180c825f5104bc06c6a805fc0cff06dc9ae84007e0bad001f9a067f699f98cc0cff81dbe60819fc2d89a067f6862080db534061a82067f0b58cd033fb4263,
n 51 8 [33,9,0,1,3,4,2] 0x64ec993b0c00c9d93273980003fa4b000078fe7c960001e064ec99388c32702b7b240ae248000785710000f032711993b21938447e49237ea1b239fd49088fc3600007ba0007aac0003c194fc005688193b264e230c9c223f2d8eb02b005f921594000003c0ac5fdea8158947d5327a6f0614dda1b0a6e661b0a6ed7429b85d0a6e1a6e10a6eda6ed0a6e1018537680c29b869b8429bb69bb4537,
n 51 7 [9,0,1,5,4,7,134,2] 0x1923c91d5e435ddf3c8eb9fb92dca0c01de6819fda09be6c0f1c91c4ad11a8787c7d1ab8f98061ed0b63523cd40757558fe6aa353da10b7938833b1e48d8d4c1e631a87e47ab2984731f9b42d082f2eb975,
n 51 7 [82,9,0,1,5,4,7,2] 0x3b9557f3c8eb86db98334137cd81e39238f1747b1f300c3da16c6a479a89dbebdf3559a5ed085bc9c419d8f246c761fa284731f9b42d082f2eb975c91e48c527685a10f1f83e7f103078fc1f3f63,
n 51 6 [9,151,0,1,5,7,2] 0x1d230e7691ed9a0b6275c8e3c5d1eb42d88191c1701f4b1da0616f26060cec89a3fcd2f3ef98083ef307cfe2a8473ae4611f4fa2b42d082c0c6c7f047f32bf3,
n 51 7 [9,0,1,5,7,2,14] 0x2dbf5e71620e0000bfd1a2c75c00bfb68da67e633a3c0ed79800bf8eb805fe8c7a1ed3ae6ba18b05d6a2c2b7b79857179800bf8eb805fc85e23ae15c5d0ae8dd00127c2b88206f3a8c83d579818febc0c005fceb8ec68fe760675c06abaf555581bb5340c20336a1552607101a4ea8856c6f30acabbcc005fc75c275e42ec63ae0b6e15997740049f0ad8c10eee6301938fea271f80d8d5,
n 51 7 [9,0,1,5,4,7,2,158] 0x32eb9c58d7069fbcdcc75d36d04d73fb34137cd81cad180f17342f13647a3171f300c3da16c40d5018ec06a80d50368185bc981833b33fcc6a5ff637342ec6005f31c584731f9b42d082c0ea075,
n 51 8 [9,0,1,5,4,7,2] 0x17f39d1c5b2637f8b39802fec802fe011785b7200f8045e00bfb20838002febb033f8fe7d9a31f87aec0cfed668dae819fc28ba30ba067f6a2c16dde6b6e567fc0e067f6bcc017f11959253d92b2a2788c017f654657c5c5b72b895c546e82dbbcd6dcac061e2db8052ea334067f04017f64a43e762322df9db200bf88d46ab3657d5d364fd556a37416dc965f55b7798b6e00083ea334067f040d43c07cfc569301e3f005fc46563cbf64acd81e23005fd9016dcad8caca00b6ef35b72b6316dc0297519a033f82008395b180c0d43cac17fe0301e3f,
n 51 7 [9,151,0,1,5,3,4,2] 0xd91873f48eabba363fafeb48f6cd199a0b62e64688de9c78bc7ad0b62064705c0636cdc07d2c768185bc981833b2268f2349938d907057ed370107da046f0397e2a91b991b9e98de98d8ad0b420b03157117023795f47,
n 51 7 [9,96,0,1,5,3,4,2] 0x2721cfdc8d7752f36e60cd49b73416c7205d14adc78bc7ad0b6202dfe40c007f480fa58ed030b7930306711e1e4373698bec5f4cda66d7b8bdc5502f902f95b4ada45685a105818abd98757c0e9e56032f,
n 51 8 [9,0,1,5,3,4,2,14] 0xb6e0019382dbf7bbf62c83a2fbbc5f483ba72f17868b397ee1bbddfa777b6fddc803fd4db68da674dc674666d5370c9d86c9e8c7e9edc33531cce6c6698ed9b35d0c582e80adecadec2b895c432761b272178b0c5b74d85714d9ddc5713bb80093e15c4103366781d474bea8ea3ea066cbf030c9f0c76490f3b03618b6f36a946bea07360355b5f4d6ab03eaa68184066d42aa4c0e20349d510ae7b95bb70acab9589864ec364e42e3dd862dba6c2b32e9b159432dee80093e15ee7043bb832de031817d4302f01865bd5]
def nb79 : Array Node := #[n 51 9 [9,0,1,5,3,4,2] 0xc9d876de6d93687cdb0cc9d93273981078b398107e92c0839b3fc96083993aee9b9b3bd92c879b37d774ddacadb86e9b99925fbf330dd37692020e8b107769bb51664e232b4417b2565acf11993b2b6e5beb7b24adecb6b6e480838f2be20838052e56714f354dc132765127e762338f79db264e235b725093f50d9aa7ea4adb86c041dd10755820ea6e697cfc0c12e27819aa6e0803a78072f8ad26008de64e232b24ffb256b03f11993b2b6e5beb1f079256a5cf2dadb9220e3caf2802378052e56a5df354dc10041cafa380c01d3cac065e030046f,
n 51 8 [621,0,1,5,3,4,43,2] 0x25de232b64ac4612ef656d860a03cad860ac09af5b076bca738bca2ce656457d287ffca2b2f43fffd0280f5b319584700ad92b5db720d98402b509782d3335b19b4dab66ba1282eb457b1195b256237b6400280f2b7b0501e1fff15efa7b143ffee8b3042b7b0425dec9d918ed9097788cec4cec00d4f0280f698a03cb676d305629594ceca3b343b841dcd3b043887800353c15b25602eb9d9004cb60adfd302b7cb665da60ac52b29c7715ab9a99c24ce6b5704388780000d4f,
n 51 7 [0,1,5,3,780,4,2] 0x9618bcbf098e74b23dc46edf276e231eec8bebda667ff246bbed31b379253980cef1339972292d8d2632580009b226bb6e4d0a73348cc29da934014f089704006f68973431c250431da2813644c461790596ded27b2d85a41629dfc7a3a20f6f85f47058a2b445019df1342c20b3620b5b276463b65ac46764b5e99ac93bd31d8ad7ed604cf3583dbe0033bc501576b343b841dcd6b04009c0830f,
n 51 7 [190,0,1,5,3,54,4,2] 0x1391cebbcdde453a453a7b9aaeea52fa2873760a45384de84c385e4bb82d234ece8f05c070b4985c982e4f23b23001fd23b0771df4b1f8c216efae16f647923c86f4d253af001bc28afe8c7eb070b070a2f61603,
n 51 8 [190,0,1,5,3,4,2] 0x83f618044f82639c083f64083f39833be2d9099cc083f640089f24089f258004d909aec33bed640089f24089f0a70cefb49033bdd0cef845352f85d0cefb45009b213118107ec80113e48113e5b0089f033bc52b9374ae4c5033bdd0677cd80e16095859a0cef82041fb2099d82676041f88c0089f698113e48044f809a06fc50133b14009e3c04cec101c8f0363f001c8f020fc4613642623020fd90089f0001c8f033bc50135e4f8a067794c19df19809d18cc19df340bd3c00227c0130302f4f,
n 51 8 [190,0,1,5,3,4,43,2] 0x26c8988c107ecadb0c044f84c7382b044fa56c2f4f29ce2f28b3995915f4a0cef28acbd0677f40227d6cc65611c013644d76d6480e0158677c16999ad8cda6d5b35d094175a2813644c46f6c800113e56f60227c19de2bdf4f62833bdd7b3480e15bd82083f64ec8c76c820fc460d8fc133b133b0089f698227cb676d305628267651d9a1dc20ee69d822f1fc1b1f826767b5ce2313644c46b9d906a789876bc15be2f4f19769839bcb60adf699972dc7714132b163b94dab8cc13a319b573415be7b00227c04c0c15be3b,
n 51 8 [30,0,1,5,3,43,2] 0x112f88cfbcdb27de6c46112fb2112f9cc37ff16c9f78b39844bec9f7e92c37fe524fb94961bffe9202b6456bb01586c3a5ed247dc361d2f0920dffba1d2f08a2b743a5ed14225f118ad91588c225f64197006ffc515ba2b141bff741d2f35d60815bd8202b118ad901592002b0d80ac51594c1bff140267759a0e978207a7e002b3d80ad91588c225f641970015ba2b141bff741d2f342be982eb341d2f04019722fa60303d3f22eb6030a6bf,
n 51 8 [0,5,3,4,43,2,11] 0xaf20173892e00173856865ce230b9c567b092eb67b125c0b9c465ce00cf80ac9dc02be8747ca8ee15943a3fd47702e71185716173857d0e8f948615943a3fd21824b96d25cac2380ae8c2002b3d817388cb9c0dc05610e29ff690c7dc21c53fe121824b96d25da629ff696c1d1f7453fe11456e8a7fda289d44ea002b3d817388cb9c05c2e7133b133b001590c125da692e5b125c056289b594c1d1f14000dbc4c0cd0a7fc1,
n 51 8 [23,0,5,3,4,43,2] 0x173b25cec3002e764b9d8602b277002e764b9ce6173857d113f9486159444ffd21831b96d8dcac23889fca5b02e764b9d7602b087147fb4863ee10e28ff090c18dcb6c6ed3147fb4b6113fba28ff08a2b7451fed140b9ce65cec85ce26762676002b21831bb4d8dcb631b80ac5136b29844fe280029789819a147f8215918353f813006372b7b0b9c637089fc515ba2b14227f740ac03de0815bd820560e6f54260306a7f,
n 51 6 [0,83,5,43,7,2] 0x1d39c5e51673eb3e62343c90c47e6ca1863f9f5e618e86e85760bbfcad76164029ee84d382e82eff0a877c289fcc89c5dff81c2f3056c9581b80c3d906f7863800bbfcb61e0917805dfe00297f0364ec8c76c819180d575eaaab03e8ede6068603799d90eae303080dc750aa11c78180c3c0611c7d4030f,
n 51 7 [0,83,5,3,4,43,2] 0xde2343c90c46006f64d38033e0283cac019f0566d379a721f4e7179459cfb975787fd18e8618e297f18fd437452ffd052fe0a0f14bf920bfa34e15d8426f2b5d8720aeefc289d0c89c84de89c2860b4d139a7227698469d13ba18b05d00ad92b0377b64b61e0917bda18cbb4decd39eda665c69d78be18e00084de00297f0364ec8c76c8188c80e01590c0c69eba6a8d381e980d56d7d35aac0faab8c0c20371d42a81cde06f603039bea7b,
n 51 7 [0,1,5,54,43,7,2] 0x74e721f290e73eb296232b64ac4696c9070c74be92c31c83ba0ad92b5d84764cbba00121f2b25805652e15d8121f2b5d859a3742b60ba0487c2121f0808fd2c023f090f808fc24b04777ce232b64ac46f9d90adf3ba03ee000bc001ef028cac905e0243e0856f9c10364ec8c76c819180d575eaaab03e8ec96062f2f0192cec2f2fa89d40c2380c4c0ea11d571818406e3a822f0bc02b3e7,
n 51 8 [0,1,5,3,54,4,43,2] 0xdae232b64ac47b5d95b618002f2b6182b45700ad92b5dae764a300aca5c000bcb6002f699972df4e721f290e73ee5d8efd18e41c31e3b8c7e907763bf48ee002f8ee42cfe96c0d5c2bb1ab95aec3905ab85838973076aec1c225c169b075b3076984b6011dc0d5dec4656c9588ded900000bcadec0017801ef028cacd23e23bf4f618e4770d5c10adec10364ec8c76c8188cecd4be76015831be065bae9aa5b0369d44ea0699c06260752670355b5f4d6ab03eaae303080dc75045e0f80567b,
n 51 7 [0,1,5,3,4,2,655] 0x1f636050f800327d6d8736469b61ad88fa76e520e29dbf441ca72f16468b397288c051fd6cc65611ca5b08327c20327c5dff84913e08327c20327c0fb0d80c9f0a3f86c25b32efba1282e80c9f0b0713c00327c162343c32188c2f0c165b7b1b3d96c2c6c162bdf4f6285ba0193e0856f6081813d5b2bea84c0d781e030173b231d80b819180cb751b54b606360329b594d653032aae303080dc750aa0b037b0182ea7b,
n 51 8 [137,0,1,5,3,4,2] 0x12af61868798ec304abd904abce608ff8b64ae2ce60957b20d0e5b28c23823fca5b6ae15d86ae28c1ab84361abb4386c357023fdd06ae17435704abc465621d92b10e2304abd906870d86ae343811fe295bdba56f62811fee81ab826ae56161ab8255ecd99d88cee7e76c8255e2306870db4396c01462a8ca6047f8a06ae09abb8c35706aff0bbef1582c1a8bc12af11851a9a7c460957b20d0e1b00d5c08ff1546ea8c5023fdd05601ab80d0e1464cdf5428c4d50278f,
n 51 8 [137,0,1,5,3,4,43,2] 0x12af1195b256230957b2b6c334395b0c15e871b0d45e539c5e516732b22be9411fe51597a08ffe8d0eb6632b08e52d85763572b5d80159ab82d31abe876984b608ff742505d1abbd88cad92b11bdb200d0e56f6687047f8af7d3d8a08ff74357042b7b040d93b231db206232038057663b2dd74d52d81e980ca6d653594c0caab8c0c20371d410d5fe0159ec15b256235cec8d5c0d0ed30357056e958b1ddd0fb81ab806874cea8980c4d54ce03]
def nb80 : Array Node := #[n 51 6 [0,1,3,222,43,2,6] 0x118cc236e29e0f6c539a665bdb835b496f9b95d160c9bba2baab28070a273dc1edbd82d6dec69cbd2f6a116eaedc1d453d4cdc0d5d353294755975,
n 51 5 [244,0,1,3,6,14] 0x2330956c238bd1870b14e34e95c1610be942d6d5d3e3085ba99451df5c2ea4ad8a73309a5e97a8bd85d4277e03,
n 51 6 [244,0,1,3,4,2,6] 0x195b09996e0cffdeb657458326e2ad823a5705842e0f6c1629cd382fa50be308b7547755b574d4ca28efae1753309bb707b7064ad8a72f4bd45ec2ea7603,
n 51 6 [74,0,1,3,43,6,14] 0x4661256e0ccc26612ad84717a30fd17ab6f634e01c244e0b2f4bd5b574ea109aa49d4ca51d565d60d6e0d6cd3ff7864fe49eacb565216f864fef603,
n 51 7 [74,0,1,3,4,43,2,6] 0x8c661330edc1edc1ad84ccb7064f6f5b24ae8b064ddd15d5b04700e144e7b83db7b05adbd9a72f4bda845bd76e0ea26a843fd6d5d353294755975360f6e0f6d219e1967843fd03ad96abd6eacb56520a78659ef603,
n 51 6 [0,1,3,218,6,14] 0xb4ceba475da61241c1ed324e912769aef7c901f7292d8d26325952283d3587ba094d61e29594639270c72b18e5127896ded27b2dc4904a70ae2082538004de7dc58f5114fbba064d74d5240da7571818406e3a8550270324e0309d449c0ca6d653594c0caaa4c0e20349d51,
n 51 7 [0,1,3,43,6,14] 0x207006bf0081c2e708dbd060173815927040acd65e084caca178f632d846de5611c0aca0815f4100afa178f289385650bc7f449c265b08dbd0617384d060adf60815bd82103802f1e28add158a0bc7ba26065b08dbda611b796c4c0da6275343871303349edf5044cec4c277e002b1270158a26d65305e3c506b1f0327f13031303042df,
n 51 7 [0,1,3,4,218,2,6] 0x1e7f00fbb6c4bc184bb6c7ba0d2026f4e985a6026f36e904042fd0610bf01379acbd30648451fa629af6981f1e90e5fca0f451dee825147794042fd062b26e58314aca31ce3863958c729c71496c693192ca48253857104042fd0610bf6dc506094e000137a4f65b892782f163d4453c17bb571818406e3a8206833bdb1da0c0f6d502703238780c275043fc0c9ae9aa481e980ca6d653594c0caaa4c0e20349d51,
n 51 8 [0,1,3,4,43,2,6] 0x1ab802b7d820569a0f040b9d065cedb0b9d03ad8cc103e98cc20702e741973a0721cf80ac9dc0aca0815f410cd794d02e7418564dc2e70afa19af28e385650cd7f471c081cb640e5611c015bec102b7b040b9d065cedb0b9c00081cadec207066bc515ba2b1419af744ea6870e260669ad3ea08173b6cb9d06173899d899d800ac024f02076990396c2070158a26d653066bc50839f032cf130313030414f,
n 51 7 [0,1,5,3,43,6,14] 0x197698001afc7b96e83dda8396c7baec2b028caceb94acac6b6632b08e55b14e5fa39dd39702be9541c565ea8389b4c035f881c035f8056a0e01afcfba83806bf0bc7ba01afcadd00d7e265b7bbb3d96c4d76f61cff6c30aded862070178f15efa7b142f1ee806bf051806bf032dd74d52d81b4ea275031ce031303a8739d899d81d070189819da838194daca6b29818a0e1c06260601afc358f81bd80c4c0ea7b,
n 51 7 [0,1,5,3,4,218,2] 0x1e1f81b897c84b81b8010bf64217e026f3ae9c9235afe99f43da61497a4397f29ce2f28b3997229594639070c72b18e520e292d8d263259490aec0f3f842fd761c821e7f681e7f0085f82d303cfe026f698491477ba1282e81e7f010bf64217e06f1ca24c47828ef00009bd27b2dc4914778b1ea228a3bdd01e7f042b88206c9d8371db2060dd5027034b0780c275043fc0c9ae9aa481e980ca6d653594c0caab8c0c20371d42aa4c0e20349d51,
n 51 8 [0,1,5,3,4,43,2,6] 0x6ae02b028cadacde173aed7381b8f75dada075bd332ed340fa6b632e173aed73a07206f82b4575b73729597b1ddd2be951dc2e75d8aeab95762be9471c565e8e3840eb6632b08e52d802e7035728c02b097081cb681da63570cd7ba3572b74057f600f7856f656f6173aed7381bbdaec0081cadec40e19af15efa7b14335ee8d5c146357a89d40d3380c4c0ea4ce06bb3b06e3b5d8181b9d899d818093c0626067601278196eba6a96c0f4c06536b29aca606283870189818d5c41cf81bd80c4c0ea7b,
n 51 8 [33,0,1,3,4,43,2] 0x2e764b9c46005cec973b0c0568ae005cec9739cc2e70afa29ef28001e159453dfd0003c000bf2d8017e5611c53de52d8173b25ce230b9c00000bf2b7b000bf0a7bc515ba2b1429ef740b9c465cec85ce26762676002b09cfc000bf698017e5b000bf0158a26d6530a7bc50bcdf0bc4f130313030bbcf2e76af060d5c2d5c20d5dad5da0d5dad306ae66d306aed741ab85d06ae16ae106aed6aed06ae1018357680c357,
n 51 7 [0,1,5,3,43,7,134,2] 0x1923c91ade5cd6da6979234b5e7f92c471e4add2708f97308eb0e534b08ef36e50600ef34243ed05a1342d05af9f246f9cfb9f388e3d6df38d382c030f08ebcef685a1a91e6a035ba9574b55213e00afb13b42d55975,
n 51 7 [82,0,1,5,3,43,7,2] 0x1a790e74bc91a586f4dfb847cb9847152c23bcdb983341684d0b416be7c91be7d37ce6ce0b00c3c23978fda1686a479a8a4feba696aaadbc015f627685aab2eb923c91ad8ff5e328fa5b23b42d09febc651f7ce03,
n 51 8 [0,1,5,3,43,7,2] 0x56c8ace61097b2109788c56c8ac461097b205696569008ee11ce623b8ace61097b20cb80ac9611dc2392c477015b22b5d8487dacd1b5a6121f096e8c2d3090fb4b62ba30800ac9608ee08e8ee42cf08487da08e109788c56c8ac461097b2056f9cadf3803ee0cb808ee1580c3d1dc11c4770001ef02b7ce080ac462b64212f11a8cb66b8fab4cf91f52da8da62b25800ac07ef04770474772a5fe2711dc0267519a090f820471e002b3e7]
def nb81 : Array Node := #[n 51 8 [289,0,1,5,3,4,2] 0x1c6f618b6e2b61838dec838de7308ef167308efd2588eeb6e4b0015b22b5d8ba7dac82db96d6dda62e9f696c11dd168eee8ba7da8b071bc462b645623071bd905b72588ee2db823bba15c44770001ef02b88202b118ad9071bc460b6ed35b72d8b6e08eeea3baac47700041f519a174f8217a1e002b441c6f119f776ec8ac460e37b20b6e4b011dc2b2805d3e6a8c102b12e088ee002db815899ac0ac0f3e6b,
n 51 8 [0,1,5,3,43,2,14] 0x65c02e70993cad200173857365ce1ce17384caca156f632d84c9e5611c2ade52d81738739739cb85ce15f42ade54d85650ab7f536136981afcccb61327b4c0d7ed2d81738739739037c873e02b4c7035fb5363ee98e06bf0a6c156f740d7e11456e81afda284cb6132795bd803ee05cec32e70e70b9c1970055bc515ba2b14156f740ac9ebe0815bd8226065b0993da6132796c4c0da605ce1ce5ce4aff3b0b9c4cec4cec00569b0158a26d653055bc50099c4c0cd01afc104b4f0831f13031303068cf,
n 51 7 [498,1,5,3,4,2] 0x41fb203abe00041fb2041f8f38b3b20052f92052f92c125f240083f64083f5d8b3b20052f92052f853824be480ac5159638fb8a0041fb2041f88c59d900297c9001f7142b93158a3ee58e0561616e0572616e0041fb2041f88c59d900297c90297da6092f9209c0c5004ed628027a8cc013818cc0497c0757c013819ec027,
n 51 8 [0,1,5,3,4,2,622] 0x4f75cf904f7277002e711973b0c02be8027b883817388cb9ce5c2e704972da4b958470d1f94b69ef461004f709702e71197381b8327da2304972da4bb4c193ed2d8347ee8327c228add064fb454f702cfc00b9d865ce230b9c125d36173892e0d1f8a2b745628347ee815887040adec14f7135e8f8027b805fe05ce232e70170b9c125da692e5b125c056289b594c1a3f14000dbc4c0cd0327c10a09f03e7f1303130304ccf,
n 51 8 [803,0,1,5,3,4,2] 0xb9d92e7c6f36005cec9739cc2e706372db1b95847118f94b605cec973aec595ed6418dcb6c6ed31657b4b6118fba2caf08a2b74595ed140b9d90ad0c2e706374d85ce31b8463e28add158a118fba05621c102b7b040b9ce65cec85ce0c6ed36372d8c6e02b144daca6118f8a000a5e260668595e0868278530f898189818531780009ee01738463e29f776ee8ac508c7dd02ba3040ac4b82173800c6e7dd7a5e03098ec0ac1abe3b,
n 51 9 [0,1,5,3,4,43,2] 0x5ce232b4f57b25642af11973b25cec3032e5c9f6181971b6f997481739ce3bc5b25716732e764afac7dfec7728839594a83e58efd10701972d8cb9eabc23c77296cb9d76d5d009ec9ea7d1a7ebb6aed652abe14c9f85abb425c564cef6b57084b80cb96c65da6d5da5b47775ab8453d4785d6aed14b9c4656725f64acd73e232e76400065c6dbef60cba3b8a56f6e95bd8a8eee9ab9a699f34c78256814f34d5c12e764e09e762338ff9db25ce234c6f9daf53cec0353c564e0f035e9f9d805fe032ed31972d832e8ee532fb7b58a6edf6b29a3b8a0133970fc0cd35704039bc0353c5658df0300adf,
n 51 8 [30,0,444,1,5,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b004d9135db72686ccd2330db526ba1282eb45026c8988c001171d178af7d3d8a3a2f75ecdeb07acd7b053bb2267313653b9cccb9209af0d8097c932e1b005704e1bbb15cd08b82715c10117e061f3d80117e06c8988c4d903118012f86c04be48186c015c1303146ffe681840668dffc10117e067b00008bf026c8988dc6dec839bc8bad81d178a117eb14745ee8dffcd08bf59a37ff040130187c0980c008bf,
n 51 8 [30,617,0,1,5,3,4,2] 0x961cde536c34b2539c5e516732e4525b1a4c64b29208bb245d76dc9a1b3348cc36d49ae84a0bad14117648b88c00117146f8af7d3d8a28df745983666bd8206c91711917640c460175e1b05d792061b0057eb29818a3cff340c2033479fe080187c0626060187d3bb245c4645d94ee2332e4826bc6c09af24cb86c015fad570dc58aee34ced26771c57340061f04c0061f022bf11917648b88c457ec82b7c8be98146f8a117eb1451bee8f3fcd08bd99a3cff0405d7800c3e260300c3e013,
n 51 8 [0,1,5,315,3,4,2] 0x167f6187679b6182cfec82cfe73052f1673059fd9076725d9c968c2f2920b3f88c758518f76404577670d88ae052e63297148c2f31c576aec457146115da1b115dd9c36115dae88ae52ee8052e00b3f88c3ac4388c167f641d9c9767698ece052ee94b8a0000000014b82cfecd99d88ceede76c82cfe2307670dbb3923b3814b8a52e53051855de00a313bbc00c47d15cd115c2f5fc2f5bdd60b0d7ef,
n 51 6 [0,5,102,4,11,16] 0x43714571001c3d200cfa5949600cfa4a49ee6e29b3da511ee2fb700cfbdb8a3dc033e20b7a3ede1bbdba23c1f437f6e4b01a792102f25fb725a18e128218ed142a300ad1686ccd2330db493306f7dbedcd06f7ccdedc0ca6d653594c0caaa4c0e20349d510326a36a92061ba97b3e07edc06305fd7dbaa68184066d41,
n 51 7 [0,5,3,102,4,2,11] 0x2bc91a293dcdc5367b4c490067e6c8d3600cfa446416f450e1b90d11e0fa1b8f711a18067c86230000568961b8a88070f002bf1180afc0e1e413f2918a4b00e1e2b3f25949002ba8c02b4400afc4602bf0376919a1b3348cc36d24cc21da8668439990da18e128218ed16a9303880d275440c05cec8c7602e06460326a36a92061ba97b5e06860318e3ea430329b594d653032aa68184066d41,
n 51 6 [0,1,102,4,6,16] 0x1a18e128218ed152bdbf4a59496181f4b4949198db4363349a3dc526f0626e28f741fd9a07d8cc9b92c069e4807dc58c1a229f741c4d04fbe15c410181f24001f70016bc0ca6d653594c0caa9a061019b5040c9a8daa48186ea468781937018651f526eaa4c0e20349d51,
n 51 7 [0,1,3,102,4,2,6] 0x1d6f48cc6da1b19a4d002bf837f706e79271f6681f633002bf4180afdb63dd06887f2580d3c9081792c841e494118ed0c704a68015fa0c057e05af208f960c525805af06e792ca4802bc4d04fbe15c41002bf4180afdb7141806e792000fb80016bc5688a016bea68184066d4103419ded8ed0607b60326a36a92061ba8f59e0627cf0185a7f50bb7c0ca6d653594c0caaa4c0e20349d51,
n 51 7 [0,1,5,102,4,2,16] 0x86e94f3fa52ca4b1027a5a4a49cbcdb9a6ce5d273005700015fbad16730057f164b01a792102f25c592d0c709410c768a0057e73015fd19047dae6686ccd2330db49334876c59a90e668b3ee28ad11456c5c00afce62b209fc4e60409e48003ee086e002478571040ca6d653594c0ca031e73b731d8f381b980c9a8daa48186ea5d4f81c580c63dfac5aa68184066d42aa4c0e20349d51,
n 51 8 [0,1,5,3,102,4,2] 0x2bf6187a79b618057ec8057e230eb76e2300afd9010dde9c9610dca73086e7cbf398437292c4377a72581d7d000afd761d672ff5d875bdac83d392f4e1b0eb7b490048f0eb7b425e8da52e1d6f330970437150dc31c3aded1402bf118759eb7c46015fb20f4e4bd395be71e9c4371e9c004373ae286e2886e00091ea3341d6f0402bf650dfe76233ca79db2015f88c1e9c36f4e48f4e0eb0133dd605af803ac543729886e000e3ea3341d6f042e9bc2e9fc56930ba8f,
n 51 7 [0,1,5,3,4,2,164,623] 0x3cba4364a6c94da58c5318aea2c54bcc1bae089fb48f6cd48d9a51877b219ec867b21bd8343cf692f4bd6843bdd406a80d51d80d5019451da0354075]
def nb82 : Array Node := #[n 51 7 [0,1,5,3,4,164,16] 0x20e23734f70025bd2980f4a59192c265e9692324e5e6dcd3672e9398015ce71641d1673012df164b012de132f25c592d0370918206ed1184060f6b99a74e139b4366691986da93521c3160a43b5167dc462b3d88c565ddecbb3f00009979203ee012de8b15bda1a2decd10e108735ec1030176b233580b8191aa3ce06e6031e7a9cc0c9a8daa48186c025be2cd626d60716a9a061019b5045d2f81bd80c4c0ea7b,
n 51 7 [0,1,5,3,4,2,164,619] 0x75a4964a6c94da5d76e04b795162a52ca6668ccd048f6cd49b734a30e402f3dc97890cf6437b06879ed253d90c2d0d406a80d51d80d5019451da0354075,
n 51 7 [624,0,1,5,3,4,2] 0x24e5e6c8d3672e00027c46009f39f48dd25b1a4c64be920013e23004f81bb48cd0d99a4661b6a4d742c60bad31c44686e64311c4e602d7e4807dcc71ea26343762688708439b1040c05cec8c7602e06460326a36a9206360355b5f4d6ab03eaa68184066d42aa4c0e20349d510009f398027c4600009f0d47a6c86de483b7097340c1e0ba7344b820a2f21800027d749e0344b7aa9fcf018913d5,
n 51 8 [0,1,5,3,4,2,164] 0x9ee013b84979b2e7002771193bc979b09dc15d741fd04b79441d743e53b704b7f441c09dc464ee62ff8b09dc125c949725825bca482bd184227ed0975ccfb68da113f084b813b88c9dc0dc227ed11824b9292e1b089fb49025bdd089f845eb0ba113f68a13b892e0004efd6864ee2309dc125c94972b7b125c096f14adedd2b7b14096f74113f342b88704ac439a089f82275040fc8b8180b1e2606018f82b82f9e04ee2327701709dc125c3692e4892e002b89b594c096f14000dbc4c0cd044fc1040ff0ba3f1303130307aef,
n 51 8 [30,0,1,5,3,4,2,164] 0x2be402774dc979b013b91a6e4bcd8015e1b8bd65ea1b84ee468beb8b2918a4b63498c965240578ae6d1b428ae13b88d3b81bb48cd0d99a4661b6a4d742505d68a2770125cf6233ad3b88c4ee24b95bd925c12de2bdf4f62825bdd7b340afd66bd83513a88b80c4c0c00ae463b0170323019351b549031b0194daca6b2981955340c20336a0840ff037b018981d4f6009dc15e7b89dc02b140afd62825bdd089f9a057eb34227e0925c11701840ff130187aef,
n 51 8 [163,0,1,5,3,4,2] 0x277649dd86004eec93b9cc2770637258dc9621ff29204eec93baec2dfed6418dc96370d85bfda4843fee85bfc229d661c2dfed1409dd927721709dc18dc96372b7b18dc21ff14adedd2b7b1421ff7416ff342b88704ac439a0b7f8204ee732776427706370db1b9231b800ae26d653087fc500052f13033416ff042e7fc33efc4c0c4c0c0fe3c9de7b91831bcf75b0087fc513ddd62843fee82dfe684f752e684f70497cf70b09efd1c0613dc065e0303f8f,
n 51 7 [30,0,5,3,4,11,16] 0x10dc462b7b001c3d200cfa59192c019f491927b9b734d9ed27302772b3dc5c37459ec0387c592c038784cbc97164b40dc246081bb44615180567b686ccd2330db526a43862c14876a2c0c05dac8cd602e0646a8f381bd80c79ea7b0326a36a92061b0070f8b3589b581c5aa68184066d413ee234300cf90c467dc019f003ee001c3d16eb209fa1c590cd10e1087350c24301937bea26f780d0d5,
n 51 8 [30,0,5,3,4,2,11] 0x3ac0277092f367b125c09dc464ee00cf84ee57d3d81c3ca86e5653d81c3fa86e04ee232772067c584ee092e4a4b92c0e1e52415e8c2091f69ec5746d048f84f604ee23277037048fb446092e4a4b86c123ed24070f74123e117ac2e8247da289d44ea0b45e260626060ae7b02771193b80b84ee092e1b497244970015c4daca603878a0006de260668123e0813002770067c9dc4613b800ac50ae3b9f77acf5be280e1ee8123e685710e0f588734091f048ba180c199bc2603033ff,
n 51 8 [30,0,1,5,3,4,2,11] 0x2bc813bcd9974dc979b49972485e6c8d3642e057d2a1b8acbd43709dc462b8b2918a4b63498c965240ae015a2b84ee234ee06ed2334366691986da935d094175a28027707580ac92e070f14add2b140e1ee8247cd02b856091f06a2750304d780c4c0ea04d78180b9d918ec05c0c8c064d46d5240c6c06536b29aca606554d03080cda82199bc5a2f018981833ff049781fbe02772174ee230002b74ac578eecd735d383d66cd70424b80b3e03083fd4107f018167d5,
n 51 8 [23,30,0,5,3,4,2] 0x9dd9277618013bb24ee7309dc18dc9637258a43ca4813bb24eebb0c57b590637258dc3618af6921487ba18af08a759870c57b4502773993bb213b831b86d8dc918dc0057136b298521e280029789819a0c578204eec93bf5a184ee002b15d6ebac50a43dd062bcd0ae21c1759a0c578245d0c061179e13018215f93bf5918031b92c6e56f631b8521e295bdba56f628521ee8315e6857024782574668315e095bd80c22f3c2603042bf09dc00637,
n 51 7 [611,0,1,3,4,2,6] 0x6b5f48cc6c21b19a410228f837f701379274a0ca0f4cdd04a330228f83000ffec9b960c525b1a4c64b293100707d80228f4188a3db718344b6f693d96e249ec3c58f5114f61eed5c606101b8ea081a0cef6c768303db019351b549031b0194daca6b29819554981c40693aa212df0aede6e10f76d897830976d8f78303e3c2be9f3748e3863815fec31c02b85f378b9b80c055f500abc07cdd5,
n 51 7 [0,1,3,4,211,2,6] 0xa7f8015d0625f6c25d063ddb690217a46da1b02178da4d012df837f702179274c19220478d8a6bc360e1787d97a6becc394d012df83000ffec9b960c5fb2f4e3bbf7d29c71496c693192ca4c4d03ec2bc404b7d0612df6dc5060003ed27b2dc493d978b1ea229ecbdda9a1cef80cda917550677b63b4181ed80c1ccf3b1c878ec7b1f03045780c9a8daa4818d80ca6d653594c0caaa4c0e20349d51,
n 51 7 [30,0,1,3,4,211,2,6] 0x460c1edc1eda4364c1927243692b4c38b064dc57454bcda15da7b83db3da070aefbd8343ded25e97ad01aa3b018ec06a80ca51d50182bb42bedc1edc182cfe5b2f4bd440ea075,
n 51 7 [30,0,1,3,4,6,16] 0x350618ae0a0da8ae90a1fa52e0c9601af4b4c192331b686c669344ee3ec126ed1370402d793725805af00d792c9b927ddb6f7067b6d9f741bd9a09f7c2b7b0400d780fb802d789b8adec02d781a0daf6cd68303db54d03080cda82064d46d5240c3600b5e4dcd626d60626e2e7bc0dec06260753d9f76d80ffe0c03ff6d9f741fd9a07d821f7000b5e26eeb208f9c7137000d78247e030e77d41cef01848fd5,
n 51 8 [30,0,1,3,4,2,6] 0x457040e91982071b19840e04ee8327740e49c277fb28205afe9bf7d040b5e53409dd064ee405f26e13b81039240e4b02d79492b7b35f60becd0aef60813ba0c9ddb613b810395bd840e02d78a56f6e95bd8a02d7ba275343871303348bd4102776d93ba0c27702070d90392103800ae26d653016bc504c9f0b9cf130313030241f700fae77cd0aee9c17d9a15c80fe0813ba0c9ddb613b800ac50ae3ddf77ace5fe280b5ee8040e45f9b80c1327c26030241f,
n 51 7 [0,1,5,3,4,211,2] 0x9ebd7625c8c25d76004b7c8d36042f1ce923246c6f1b3e8786c203f4872fe025be468ba3aae523168cbd20eed1f4a41c525b1a4c64b292d5d814ff096faeda466853fda053fc025be686c0a7f810bc36d49ae814ff5198768a025bebb096f88e2bb0010bc0fb2dbda4f65b893f62c7a88bf6e80a7f8574ae14ff340a7f8180b9d918ec05c0c8c060e679d977bc761ad781822bc064d46d5240c6c06536b29aca606280e77c066829feaa4c0e20349d51]
def nb83 : Array Node := #[n 51 8 [30,0,1,5,3,4,2,6] 0x4574a0748d9970da071b48cb84ef769b40f41c28cbd43751f4a86e13bdda2e8eab96ec525b1a4c64b292009dc115c207250386c8ae05af748af46e915decadec0a30aef613baed3b81bbdaec2072b7b103816bc57be9ec502d7ba457051915ea275034ce031303a93381aecec1b8ed76060dc064d46d5240c6c06536b29aca60628387018981915c264f81bd80c4c0ea7ba3eb6ef7828ceb09dd769dc0dc7baec2b028dda314e3ba457051915c103b9b80c055f500abc07cdd5,
n 51 8 [33,30,0,1,3,4,2] 0x9dd9277618013bb24ee7309dc000bf2400bf258bc7ca4813bb24ee2309dc000bf2b7b000bf0bc7c52b7b74adec50bc7dd02771193bb213b80017e1b002fc9000bf0015c4daca6178f8a0f69e1737e260626060f4fe04eec93b88c27700158aeb75d6285e3ee80005f917128f80c1ed3c260307a7f2778af06115da1b08ae661b08aed7422b85d08ae18ae108aed8aed08ae1018457680c22b862b8422bb62bb4457,
n 51 7 [30,95,0,5,3,4,2] 0x92179b234d90ba446539c591a2ce65231496c693192ca48180f88c603e06ed23343689d244e1b6a4d0c709410c768a0602e76463b0170323019351b549031b0194daca6b2981955340c20336a08201788c603e737b1199725bda4f64b32e4975fd16f653da2cb33e2bd823eea305eda7b35898184cd6f6030301f39900bc460007dcc6b9af142cc7d668584166f582546f0185d416033acfb821de167b,
n 51 8 [30,0,1,5,3,4,2,16] 0x86e9002fa52ccb92c00be96932e49cbcdb9a6ce5c0027704378b2590dc00be4b00ae2b834616a2b84ee734ef46405f6b99a1b3348cc36d49a90e18b0521c0acf6de2b7b15bd9d613b9cc5640cf7b398005f01f710dd162b7b21b80091e15bd82015cd626d6015b98ec79c0dcc064d46d5240c3621bc59ac4dac0e2d5340c20336a08bbaf037b018981d4f60ac2b9dbf5bb700ace69dfacc5fe3dce61f7021ba2dd67cbf20e8bdee6a97094b9bbdc10002f83bfe03161fd42c3f01877fd5,
n 51 9 [30,0,1,5,3,4,2] 0x9dd86065e6d864eec93b9ce1bc5b26b3f8b3993bb2032e48cb92e1b9492775dc573ddfb25d2f40efaee2bb5901972465c3715da4a1bbb15c22f585d8aed149dc47d67baf65153e84ff1193bb2032e36df7b065d0dc5eb7b77adec54377515cdeb2eb783d670af3515c12776516be762339079db24ee2301970d8cb920cba1b94d141ed629fdbdaca686e2804ce5c0f033515c1008bf009af402f81a00fc0c0187c9dc47d6432f6576debb7f1193bb232e36df5b043717ac7c1eef5a907c54377515cdeb52e0f5a8d3cd4570401975dc7f47018045faee7c065e030061f,
n 51 7 [0,1,5,728,3,4,2,11] 0x17692d92461cfd15d458a979947fc218f8172302e46b695b4a9954cb29cd218fb48c1b9a91b34bd6820b23432eeb695b497a52184390c21d0ea03548c0b80d501954d501aa0354075,
n 51 7 [0,1,5,3,4,534,2,11] 0xe6309f1d1f9333ca3bf2302e0ae5b18e7ad91a175b27a2ba8b14a6298ca134123db04d046669461d123432ee8633ff413790c2bad90fa5eb42d0d596a91817a81aa037f5b54639ea65532b42d55975,
n 51 8 [227,0,1,5,3,4,2,11] 0x2b732305f3c0ae0158c73c92179b234d90b815f4a20df28acbd106ff403b7c462b8b2918a4b63498c965240ae01590c7c201dbe23076f81bb48cd0d99a4661b6a4d742505d68a000edf15a180edf432d815c2b43490c52b74ac543e90cd10e1087350c1a89d40037f00edf1183b7c05ea2318e79351b54918e786ea536b29aca752aa6983fc12eaf9b50445878000dfc01301702cf9180b3e02e3dc4725cb60575da796e4b920ac52b29bc7166b9a036f0576be6cd70445878000037f,
n 51 7 [0,1,5,3,283,4,2] 0x92179bca6c85d2c8913c4695cf6522be23004c9136999724a738bca2ce65c8a4b63498c965242ae00dbfd91b7faedb934366691986da4846e25c1001bda25cd0c709410c768a162343c90c461790596ded27b2d85a4161167c7a3a216b785f47058b18b4450b45c4d0b082cd88206dfe231b7fb351195726a36a9255c37510bfdac099e6b0b5bc007178a055d534c95e0827504009c081ff,
n 51 7 [157,0,1,5,3,54,4,2] 0x27239d779bbc8da46d3dc9e775297d1439bb05236137a130e1792ee0b49a72182c86930b9305c980b7f9aa6a66f535abd2c7e3085bbeb85d48f2479d34e9a4a75e00378515fd18fd12ea30a2861603,
n 51 8 [157,0,1,5,3,4,2] 0x105ec8105e42e000417b204178f380417814be4b0717b1921325838bca480105ec8105ebb075fb590297c360ebf3324261b075fb49038bdd075f8453c8785d075fb450020bd9020bc46001324265b0297c9038bc52b9374ae4c5038bdd03afcd0ae16095859a075f820041788c082f64020bc0a5f2413a82750297c36026d62809d4501330df82027504040fc092fc0040fc020bc00040fc0a5f6984c909b4c0a5f240e2f1404d765e281c5e5303afc01c04e8c01c0ebf340b7bc0020bc0130302def,
n 51 7 [0,1,5,456,3,4,2,11] 0x19496c9230e7e8aea2c54bcc86be03afc8c0b918171b48da4aa655394e00e0ebf00e46db1b48da7a5187341646865dd6d2b692f4bd016790c0b3e01c21d0ea03548c0b80d501954d501aa0354075,
n 51 8 [157,0,1,5,3,4,2,11] 0x579230b7bd22695b052f96c4d6d20a5f2485e6c8d3642e057d2838bca2b2f41c5fd0082f118ae2ca46292d8d2632594902b80560ebf08041788c105e06ed2334366691986da935d094175a280020bc568600992265b43490c52b74ac543e90cd10e1087350c10497e09d44ea0105e23041780bd4460a5f26a36a920a5f0dd4a6d653594ea554d303f8209d411895e092fc13a90c06fe2617cf02cf8b7bc3dc46107f01702cf88c7b80bc9769899226d392e4bc714132b15e394e6b803826bb0f0079ae68167c8600417809818167d5,
n 51 8 [23,0,1,5,3,4,11] 0x15b0c0056c857d0d579590aca1aafeb2190f92c0ad8c9602b5d800ad90c87c361d6661b1bc7b4906abdd1bc784515ba378f68a07b80643e5b1d60568648355e28add158a0d57ba05621c102b430456c800ace6190f92304fa86c60df524321f0d80ac51594c1aaf140407759a1bc78215a1e002b21801ee05685c902b23241aaf1456e8ac506abdd02b06e08159182007b815817540ac8d5,
n 51 7 [0,1,5,54,4,7,2,11] 0x33d0c77521fa962b2591a174b268cc6a5d8c8c1bb18bd9ae96c6f308ac12306e1e8461c2011f84d0591a197718fd18e434b2b4b630872184386a03547603eac701aa07501aa0354075,
n 51 7 [0,1,5,3,4,167,2,11] 0x6575c560ae460dc8c6da61b2342e364f431dd487e95d1b798401c12306e1682330f4230e0b23432ee8610e431bd31b18fd18fd00e100e1a80d51d819d80c76a80fa58fc60354075]
def nb84 : Array Node := #[n 51 7 [92,0,1,5,3,54,4,2] 0x248f0c0dc8c1b918da46d3d48775297d142460dc148d84de84c3bd90dec1a1e7b219ec87d18fd7b0870818ec06a81d406af4b1f8c06a80eac91e1ad88c9e00378091fd18fd12e1fb082d0dec0ea075,
n 51 8 [0,1,5,3,54,4,2,11] 0x579230707d2791f48056002f2485e6c8d3642e0ad4601594b8dae23dae06e3dc4725c36758dcfc3725c9ebc7e8c720e18ef1c63f441c6d72348778f21fa46e92c78e41df25f4904d70cd70805625c103726bed7037091821b60e93070d8490078e09ae01b5c56866d7432d9d615a192074e15a195a1878eebc70c743744d7042b4306a790fa80560c6f8180b9d918ec05c0c8c064d46d5240c37513a8180dbc062606075f4d6ab03eaae303080dc75045d7f805643,
n 51 6 [0,1,5,3,4,154,11] 0x6447d1c6da61b0a71be8aeaac51b047080384ddb04661e9461c1646862efa637a6365e97a01c201c3763b22e0341714e3629c6d4ca51c76116e3b43133b,
n 51 7 [84,0,1,5,3,4,2,11] 0x3236d30d91873f45751628d8238401c123db04661e9461c1646865df4c6f4c6cbd2f4038403844c76376f02e7682e29c6c538da994a38ec22dc7686267615c037f1bb78f7233c97919229c6eacb565347b9e102cf806fe8603,
n 51 6 [0,1,5,53,7,11,16] 0x658cfe1e2b186da636c696f34b731d7246e2d81c047e33007331b331b7358d0c5dc17a637a6430874b00e6601ccc0cd6a80ea06a81a580c760354075,
n 51 6 [93,0,1,5,53,7,2] 0x748dcfbe6460dfcfaf35d77e072306f81fb81c6dcd890e3c5d1ec7cc030f0f5fc03c40c7603e963f980c7603c0f26060cec91b1e9f4508e63f300f81c1c5f0b31c40ea075,
n 51 7 [0,1,5,3,53,7,2,11] 0x191b6986c8d0b8da58ac96460dd2c91b9ae425f31f5763231ba7b18a96c6f3330071991837331b331b73581c023f0591a1977d31bd321843a5b18f33d8c866601ccea03547603540d2c063b35aa0354075,
n 51 6 [225,93,0,1,5,4,2] 0x1b231d709183704661890d11bd344201e2063b01aa07c60616f26060ce1ae4628de98a12eb3c2c588a38197a460dfaf31beb5d0f625d6f96381ba76e5,
n 51 7 [225,0,1,5,3,4,2,11] 0x646da61b2342e36793f17ab951628da594200e091837046610b378250591a1977d31bd31b2c59486100e1a80d51d80d5019451f8c06a80eb29ddb9f70572306e4648da5ba6998443a188743036b036b,
n 51 7 [0,1,5,3,4,53,11,16] 0xc918b4bc1b918372372ee6e5dcc6c8d0b86da63648ae7161af1690e8b1b1ba78d999838cc01cccd1b3336e6660e6646862ee1643087218de98dbdb8debc866601ccc0cd6a80ea76031daa0335aa0354075,
n 51 7 [93,0,1,5,3,4,53,2] 0x1b91837231b2342e364f48dcfa793f75e3f46c84bfd332306e6668d999b7e98399c48689ed11bd38f1747b13300f1031d819d80c76a80fab1d501aa060cec91b995aeb857d31bd31b1403998073305a1c40ea075,
n 51 8 [0,1,5,3,4,53,2,11] 0xeb0aea32bb315dd79ee15d6633388f3381b8f7118dc971bd332ed392fa63665c3642f31c8d31c85c6c4609afd46bff4bd5c51b6797aeae33391a2c9a7f1652314f2de5ebc7746e7fd29e3892e36631f0fb194366735ccc038970079ae01ccc4b8cc0dc9af99c0dccc460125c135ccdd60e530774cc500667eb43333a18ac43ba708715a185743125c3725da686364314a87ee9387c543e90c01c4399843803a18cea27503103780c4c0ea10378180b9d918ec05c0c460036f0189819d9e57c7614f51b5429c0c6c06536b29aca606289ae66031303a8cc5d5f81a180c4c0ea43,
n 51 8 [156,0,1,5,3,4,2] 0x2d388d69c85c0169c46b4f4755c5a70b63c961e4f6324a3f30f279499ae15d89aeb4ebb09ae10d84d7330d84d7337426b85d135c169d7626b8b4e0a325465b0051baa3141e4f74135c14d72b0b135c169c46b4e02e2d3828c36a3242d8f0d800aea32983c9e2826b829aee3135c1e5fc202bc560b0860f05a75d809ae16c796d464a8cb616c7920f278aa37546283c9ee82b0135c05a70a3266fb2c28c4d9729c1f3e03,
n 51 8 [156,0,1,5,3,4,2,11] 0x15dd8860f02b80562d8f2485e6c8d3642e057d28793ca2b2f43c9fd169c462b8b2918a4b63498c9600569ae081b935ed381b848c10d99a4661b09266e84a0ba662805a715a1969d0cb60570ad0d24314add2b150dd135c10ac015c0560057231d80b819180c9a8daa4818d80ca6d653594c0caab8c0c20371d410f2fe01590c9ae05a703704d792e5b02b8119f92e482b74ac5001590c7b843826b8119f130189b2c06de03,
n 51 6 [0,1,5,3,4,294,11] 0x3223e8e36d30d92c6fa2ba8b146de61341719a3334a30e0b2343177d31bd31b2f4bd685a13ce0600b7818ec0636cdc065147680c76033b,
n 51 7 [241,0,1,5,3,4,2,11] 0x646da61b230e7e8aea2c51b7984d048f6cd199a51870591a1977d31bd31b2f4bd685a113018eb3c0c76031b66e0328a3b4063b0182b806fe3acf1ee46798f23252c6ca607cf2f1b78da059f00dfd0d5]
def nb85 : Array Node := #[n 51 6 [81,0,5,4,7,11,16] 0x63461bbac6471f6e1aec696f34b89f392d05a1362d04d19b40cd60726060ce06a80d50368185b91b18bb8580747da16840ea075,
n 51 7 [81,0,5,3,4,7,2,11] 0x1944ac7dc033e46019f234b8be725918067d2c9898e1bb1918f93d8dd4b63f309b1691ed9a09a333416c981833818ec06a80d5019ac0da0616e0b234317703a3e0acfda16840ea075,
n 51 7 [121,0,1,5,3,4,2,11] 0x191b6986c8d0b8df431dd487746de7f66d67691b6c375f1b682cdfd682c8d0cbbe98de98d8c7e8c7eb421d0ea035476035407d2c7680d501d42b8acfba172342e464a58d8ac7d09d38ad0ea07503,
n 51 7 [0,1,5,4,7,11,16] 0x20e6315e40f1c7b98e2c8d16630567300afec6b82b232598c0997a58045e0159cc0f1da06e163040dda630a8c02b39b521c3160a43b5160265e96331ba799b49656631590cc62b2ee05ae158f93d1615a1a2c04cbc9615a1a590cd10e1087350c1030176b633580b81b1aa3ce06e6031e7a9cc0c4c0eb16a89d40e2c064ba8dc7d5258132fa9a061019b5044da781a180c4c0ea43,
n 51 7 [93,0,1,5,4,7,2] 0x13af11805fce60005fc46017f217f3118f1c000bf88c02fe06ed2335d0f582eb7ada02d7fe633212fe076bce22343732188e2730ae2e85686e80b5fbcc2b8f9a2688708439b1040c05cec8c7602e06460355d7aaaac0fa0379d4981eabcc0b5fd4d03080cda8554981c40693aa2002fe7309d788d8ce6016bf319db8016bf7985665de6c66d18215b18287ff21b1c4c6430f1fa2c6032af50980d8d5,
n 51 7 [234,0,1,5,3,4,2] 0x13e23004fb0c0004f88c013e73e91ba4b63498c97d240027c46009f0376919a1b3348cc36d49ae858c175a63888d0dcc862389cc05afc900fb98e3d44c686ec4d10e108736208180b9d918ec05c0c8c064d46d5240c6c06ab6be9ad5607d54d03080cda8554981c40693aa20013e73004f88cdc9e7303ee015f8572f47e84b9b75c1fb344b822b8f218f7887b90c3fde88eb3c0655ea13018aa7d5,
n 51 7 [234,0,1,5,3,4,7,2] 0x3991b991a5918eb92c646e6c6ea5b1f9b48f6cd04d199a0b62438a1a2434b3e763448616c40c76035406a80cd606d030b79303067648dcc0d1f810ef685a105a1c40ea075,
n 51 8 [0,1,5,3,4,7,2,11] 0x15e48c0a6f2b6077940fc02b5185ae235ae42e3dc469725d2c02b1970b5c46b5c85c002b4527b190731bc7631e385ae235aef1c83dec6230092e078e1518056ace16b88d6b81bb48cd3ccfb4335c11b9f85a9ae24ba58cc7c3e66d25878ec609077c2d31802d715a18b5c2b2d8f958ee7c2b432b43125c9615a1a590cc62b2a27bc7319e390cd10e1087350c1a89d40c0fde031303a80fde0602e76463b0170323018981d42baa27503354780c975251faa4b24b878ec66b13c4e06c6a9a061019b504265781a180c4c0ea43,
n 51 8 [0,1,5,3,4,11,16] 0x1e3857900f1c056231187c85c05672e002b39801ee2b3983c78b3983c78b2583c720f792c0056231187c0dc05746100159cc132f0d8f63ccc9269f9986c7b1ed240f1d1678e90e02b11856861e38565dc00f702b20679205686481e3a2c2b2bb7878e01d3815a18202b1188c3e02e02b1e700159cc132f24a8ff50d8f9bea48265e1b03c7459e3909fdac3c70f63cd2ac78182501f03343d8f04137bc005643,
n 51 8 [93,0,1,5,3,4,2] 0x64e2332721700327119939cc1e3f4960f1d149e4b0f1c0c9c4664e06e105f688c16bf0d8417ccc946bf9986c20bed240f1c20be13c77420bed082fb40c9ce664e230c9c0adec902b892078ee85710f1c03a702b882064e233270170c9c16bf24c1bf50d96ebea482d7e1b03c774f1d561e3820be6985fc0c12d5f819a082f821b43e002b440c9ce664e230c9c0aca07e48159972403b702ba3040ac4b821e380064e05626a81581e7d5,
n 51 7 [92,0,1,5,305,3,4,2] 0x491e1a4a8b152f323c323c31b48da4ac6563691ed9a91b34a30e0bd90dec1a1e7b497a5ebd90cf610ef6063b01aa0329475406a80d501d5764786d32f4bd0976dd7050f82d0dec0ea075,
n 51 7 [0,1,5,3,260,4,2] 0xafc4602bf618002bf6180afc46c0cf619af7c96034f24205e4b1e2792539c591a2ce65231496046fc21de4b29205700057e23015f81bb48cd0d99a4661b6926694ed12e6800de6612ed0c709410c768b111a1b990c471398087792007dc0021de862c62d1150d17134438421cd8820602e76463b0170323019351b549030dd42606c0df018abd4975f0329b594d653032aa68184066d42aa4c0e20349d51,
n 51 7 [92,0,1,5,3,260,4,2] 0x491e188f0c8f0d2d29692a2c54a595d691ed9a91b733346651877b21bd8343cf69180f9ee4b94f6430b42063b01aa07501aa5147680d501d4e64786604f9815e5057685a1450dec0ea075,
n 51 8 [92,0,1,5,3,4,2] 0x4ee23277618013b88c9dce5c27704972525c9611bf29204ee23277037050fb446092e4a4b86c143ed2411bf74143e114f23e174143ed1409dd864ee2309dc125c94972b7b125c11bf14adedd2b7b1411bf740a1f342b88704ac439a050f8204ee2327701709dc125c3692e4892e002b89b594c11bf14000dbc4c0cd0287c10624f078ff13031303079af02776193b88c27713dc011bf142b940fdd6047a8cbc5046fdd0287cd0af460af33e8cd0287c1125c0027722e2f8f0184d50980c2b81d7d5,
n 51 7 [625,0,1,5,3,4,2,11] 0x1cd2d3248c39fa2ba8b152f309a091ed9a936e69461d123432efa69d3497a5eb42d080271d80c6d20328a3b4063b019daa4bc0b1e2dcf5ff78f72338e79196d237565ab2f1b78da059f00dfd0d5,
n 51 7 [0,1,5,305,3,4,2,11] 0xbb4b4c92342e9e8aea2c54bcd5cbe0287c8d0b91a171b496cac656394e68287da47b66a46cd28c3820b23432efa69d3497a5e80b3c86091f6843a1d406a8ec06a80ca51d501aa0354075]
def nb86 : Array Node := #[n 51 8 [92,0,1,5,3,4,2,11] 0x2bc30f35e02b24b84ee234ee42e057d2846fca2b2f4237fd09dc462b8b2918a4b63498c965240ae0158287c213b88d3b81bb48cd0d99a4661b6a4d742505d68a009dc5686277125c90ad0d24314add2b150fa4334438421cd4306a2751e3fc0626060057231d80b819180c9a8daa4818d80ca6d653594c0caa9a061019b504312781a180c4c0ea4324b809dc85d3b88c000add2b15e3bb35cd02bb017cd9ae0824bc86009dd80de0313544c06057,
n 51 9 [0,1,5,3,4,2,11] 0x3dc6d5e3df200b3e9d5f4b043d325d6c65c5642af5b92e919700f71187b90b81ee57d646ff5e39441caca536f2bc7e883807b88c3dcf41f1607ba4b92de3b19279ff6325bc7292bfff0b003c335da12e2b2617b66b8425c03dc461ee06f35da234970dcd73324f3de661b9aed24f1dd9ae114f3be1766bb450000f71b57a181ee92e5b454fa13fc92b35cf96d25c93c714acb59ee95967bc53c77535cd34d788704ac439a9ae0b007eac03fa801bf8ac9d9e06c04fa805fe01ee230f701703dd25c93a0fd436836fa9292e1b3c7299b4fdac5407fb594cf1c54d734cb5e06096f7c0cd4d704041fc00dfc567fff030059f,
n 51 8 [0,1,5,583,3,4,2] 0xc2ecb0bb0c0185d9617398c2e1fb792c14bb192cf43e52400013d85d760009e1fb796d464815997240a5d1652e28f43e8b0027b5760009ec2ebb00027b4360004f00e1b00027b5d0004f297740297006176585c0dc61705192056164814bba52e280000000052e0c2e06ec2ec8c2e0a30da8c90fdbc36052e294b94c0561577800ac4eef00013c01c004f340013c3047c005643,
n 51 8 [0,1,5,3,238,4,2] 0x50ec943b0c00a1d928739850e1c9796c75815997240a1d9287398697292c34bb192c6970edc00a1d92875d8e6fdac8725e1b0eb330d8e6fda4804a7800ac25c1a5c56970c71cdfb450287642b430a1c0adec902b89234b850e0034b85710a1c69700094f02b882050e73287642870e4bc93df7d4365a0fa921c9786c5615b7800ac548f069715a5ca600eb05d668737e086097800ad1,
n 51 8 [0,1,5,3,4,626,2] 0x2e764b9d86005cec8009ee005cec9739cc2e70afa20ff28838565107ff441c18dcb6c6e5611c41fe52d8173b25cebb015d184005612e0c6e5b637698e7bda5b083fdd1cf784515ba39ef68a05cec97390b85ce31b85ce000c6e56f61738c6e107f8a2b74562841fee815887040adec102e739973b2173899d8391e002b076bc18dda6c6e5b18dc056289b594c20ff140014bc4c0cd0e7bc10c13f0cf7f130313030cf4f,
n 51 7 [23,84,0,1,5,3,4,2] 0x3795072e46b8a3608e1cdd82330f4a30e097f43ce98de98d97a5e80708070e4ec016f14e3629c6d4ca51c76116e3b43133bbbcdde4914e37565ab29a3dcf0815fc16af430188f4c6f4c6cbd2f4038403842c221f1137c221f02bf95f47,
n 51 8 [23,0,1,5,3,4,53,2] 0x6676733aec7bb236c398f94c7618db20002794e7179459ccb917acbdd2eef5f4ad2e31b8d98fad8ca1b335d8004fccebb3364031b80009e66eb072983ba6628ccfd686667431588704a78438ad0c2ba18c6e1bc6ed3431b218bd6ef58a87d2180388733087007431981b276e63b640ce60052f0189819d9e8bc7614f51b5429c0c6c06536b29aca6062800279980c4c0ea331829e0686031303a90e6bf5918667f2b315807bc094fbae2bb30af6631b86f1bb4ccb86fab8bd6ef58bd5dd0004f198013c01c4b8cc3338333e030ea7d41d4f018667d5,
n 51 7 [23,241,0,1,5,3,4,2] 0x6f2a0e5cd57146de6dcc19a3334a30e097f43ce98de98d97a5eb42d0818ec0636cdc065147680c76033b3cf93cf9252c6ca607cf2f1b78da057f05abd0d511e98de98d97a5eb42d082c0cec0c299f02bf95f47,
n 51 8 [23,0,1,5,3,4,7,2] 0x16bb2b5ce602d7656bb0d2d934b80b5d95ae736364031b834b85aecad75db726f5b42004f07ac2d0013c6374b19f599b49634b98dd61698c5ae2b4316b8567585686568631b92c2b434b2198c56494fd2e63697219a21c210e6a18206c9db98ed90373018981d42baa275033d1f80c9752547aa4b31b8d2ec66b13c4e06c6a9a061019b5042b9781a180c4c0ea431591829bd90aceb0afecae8c6372585665c9641cc62b1e5fe97319a5eb39aa5c252e6d670416b814de0305ffd40bff01829bd5,
n 51 9 [23,0,1,5,3,4,2] 0x1eec87bb0c003dd90f73981eec6e4bd2ec64a28fd8c97a5ca4807bb21eebb0027b596370d8013ccc93d2f9986c009ed25a5dd0027845eb0ba004f68a01ee36af4303dd8dcb7d67baf24ace4be5b63725a5c52b4417ba56687f15a5dd0013cdeb10e09588734004f0403dce61eec81eec6e49bdbea1b426fd496370db4b94d14ded62a03bdaca6d2e28009e699c7c0c12cbf819a00278201d9e02d5e2b374f81802bf87b8dabc8c18dcb7d6432f24ad4ade5b63725a5c52b24ffba56994f15a5dd0013cdeb52e095b057cd0013c1003dcafa380c03b3cac065e030057f,
n 51 7 [0,1,5,3,4,2,627] 0x117cddba3a5c3a4539970a770e29d232e00d3f769b70f3695d94085fab19d7aadbdca7a6f1479e2eed163ce5bb1496c693192ca48489fede32f47b8c89ffc61316782bb089fe069f5d84f3821b3348cc36124cdd094174cc5881ebe16057f05806ff1063bc01a7eec87d68617760b2dbda4f65b0b482c58f51142dd880385841600f106a29ff9d8527c760327d42ddeaaec45c76bb00d3e764d46d524ec360c5de298bbd5752aae30ee107771d42a82f2e2cb05d51,
n 51 7 [325,0,1,3,4,2,6] 0x293d2331b086c6690401a7f6dfddc39274b6ca0f4cdd04a330069fdb000fc975e4dcbb6292d8d26325949880385841600f1042db68776436d85dd82cb6f693d96c2d20b163d4450b76ae33b08edc750aabb3bdb1daeeadb3b26a36a92761b04baf14975eaba95505e5c5960baa2033f719ff3c130f7b8c04fe08034fb6c0d3ebb1eedb0e1c970e14e81c91f4faac4b9425d562edf179b82c049f10093c17cdd10387,
n 51 8 [325,0,1,5,3,4,2] 0xd3ec304cf36c301a7d901a7ce600f2f8b39803cbca4b00797b192c03cbc149e15d80293cfb3ebb00527843600a4f330d80293ccdd0052785d00a4f01a7c461d6862301a7d902672499cb6248f9200797ba07978a01e5e005278205278038052780d3ec9173b119173b64069f11813386c99c91247c36007978a0797aac000a4f040a4f7180527860bf859e582c1ecfc069f5d859b05bd76034fb204ce49338538923e48079780000149e08149ee300a4fb3e8e0b0b3017f82c1ecfc0267,
n 51 8 [628,0,1,5,3,4,2] 0x33fec31317cdb2098e7067fd9067fce60127f90e730093fa992c049fc264b0127f054fb5760153e135d802a7da1b0054fb070d802a7dae802a7c2e8054f804d90988c0026484cb61317920093fba093f94c049fc00a9f040a9f3402a7c19ff64133b04cec19ff1184c5e4827504ea131786c0127f74127f298093f80153e08153e68054f860cf8497f809d51067fc0dc26c84c0dc19ff64262f0d84c90986c262f24049fc00000a9f340a9f0404c065e8809a9744013030c18f,
n 51 6 [0,1,5,3,182,2,14] 0xc93a61ef361cfdd308eea2dd0c7e84661090be8c11987a1187d37b3677b21bd859ec87d18fd00e12270354063b033b018efa58fc60354075,
n 51 7 [0,1,5,3,4,182,2] 0xf70379ef94f70371eece9b0c0507995bd87a6c8015ce7179459cfb974078f18e362f0c7567e93cfdd460ff58f4cc68c1f08fd6985760b37ca30e41166fb4ccfb7e33166f9984de5e0b4d46336980a0f33742c60ba66637b11a1e486237b650c428f7b08ef9ec0adf430d0f90da6f615cf6d30283c8618ef7d3d863802cdf0459be00ef6081b276463b640c46760e47818137c0602ef9d83b5e0141fa6a9cbbea07a60355b5f4d6ab03740004077b01a2f7c0ea7b]
def nb87 : Array Node := #[n 51 5 [0,1,5,7,150,14] 0x6411c9f37431fa1f360734ad5e1e8461c48be43f305b19d718fd18e43091381aa07501d40fa58fc60354075,
n 51 6 [0,1,5,4,7,2,150] 0x3250c77517df332e11de60dca4bfe649a56af04fe1edbe8461c3e6c0e0b6324cf837219257c63f463f4245f2b218489ea03547603eac701aa07c60354075,
n 51 6 [0,1,5,3,4,150,14] 0x320dccb9387361cfd45ba18eecd9497fa11984d1a0f82330f4230e0dc8615c1600cf8191e5643e8c7218489c0d503a80ea06a80fa58fc60354075,
n 51 7 [0,1,5,3,4,2,150] 0xaf906ee8e94f7d332ed34f748cb801e78374d9f7be6d206fd0217c638e73c31dbdfa19af801e7837458e6be2fa0ddd25839af3ee792fa4845a5ed00e9c103705a5e03cf03700f3c10d99a4661b09266e851600000de0003cf1590c0dc01e7a196c0ae15a1920735ee8e6bc31c00074f5040fc0c0b1e0300c7ea0be7801e78371d9b67cec0c1b80c9a8daa4818d80d56d7d35aac0faab8c0c20371d4102b805643,
n 51 7 [0,83,1,3,4,2,6] 0x221e9198d8436334820079f06fef4649c5183d3374104bbe0079f06001f8977c9bf60dd25825df51f9f49253803a7003781ba1c190c0dc00de83432d815c2b43240977dd12ef863a1ba02cf0183c004bbe0079e8301e781b8f741a0769815e8da681c93eff863897e84b863803a7ab8c0c20371d4103419d8371da0c0c1b80c9a8daa4818d80d56d7d35aac0dd183de015a1aa015781f37018055f5737,
n 51 6 [0,83,1,5,7,2,14] 0x649f37517d0f9e0704ebd187a1187122f90fcd4dfe433ae31fa31c8612272afe608ec675ca4bec628c7e9a56af082c0d5018ec07d2c7e301aa0354075,
n 51 7 [0,83,1,5,4,7,2] 0xe9ce2f28b39f59f3008bc05079277c022ff3640134f0aec1927946164029ee862c174192784649e133f3198c93f0385e6495f11a1e4862324afb228dda30c743740283de60a0f2b2417a1bcc00297630372039f73c0dd8d906f7863800c93c0283de680e11ccbbcc0000a5c0d93b231db206460355d7aaaac0fa0379d4957eabcc0507d5c606101b8ea08bf6f034301956fc0ea86a817fe06c60302ffea63,
n 51 7 [0,83,1,5,3,4,2,14] 0x649c39b1cfd45ba8b766c93bfd08cc1c3a304661e822b2185742e8600cfa1cd9590fa31c8612272ae9ee2af867defc332f36656f9b1463f4d1a0f841606a80c76035407d2c7e301aa0354075,
n 51 8 [0,83,1,5,3,4,2] 0xf3d860a0f9b64fadf36c300f3d900f3ce60134f8b39804d3fa4b009a79f87c960269e110f0aec0221e7e0f5d80443c21b008879986c0221e66e80443c2e808878079e232b4364ad0c4601e7b2050796c3acd23e5b0283c9004d3dd04d3c31c000029700f3c0dc3ad7d9e06e01e7b20507b4c3ad599ed30283c90134f00110f000000a5c003cf64e1be762336e79db201e788c0a0f24f9ff50d9c0fea48141e1b004d3dd04d3d560269e00887820887b8c0443c0edfc158fc568bef030075ba3bac032f0281f,
n 51 7 [99,0,1,3,4,6] 0x3ed232ff1b04fb1b197fa417d8200cde36b806effa4b01bbf7d92c06efcae223007d820fb24adecb6197f9200ddfba0ddf86383edc600fb041f61b7d92197f86c01bbf741bbf5580ddf85f4f85f578ac1617d7e000cde036b83ec97d86c32ff246d7000066f0037c182c388fc00dfb60b3ae0c00dfb6030eb83018eb,
n 51 8 [0,1,3,54,4,2,6] 0x25fed260e2a2f1b07ec6cc1c545e9041b5d76daf4741c06d7071c001b5e8c907edaebb1b5c2a2f0da8c95186c2a2f2546081c7e820e3836baedb5ce3d57038fd25838ea325838e004b95c4ae200a3041b5d76dae06e36b828c92b7b2d8545e4874e00a33f07a180e3ba38e18e0a3718028c106d70376d75d8dae0a30da8c905189d401467d9fa80e3ba38eab071c37a7c2f9fc560b0be8f,
n 51 7 [99,0,1,5,4,7,2] 0x758717945b0c0073fb20e7f61a5b20000784423e10423e07dba18b05d0423e1108f84047e96011f8847c047e1258588d0f2431185e41618f1ea218e16e80b0fa59ecadf38592c0847c20b2b0b88206c9d918ed9032301aaebd555607d0192ea52df54960587eae303080dc750aa0b03880c175440165e35f7ba00211f32e4b7598c960587d8c1000007c0705b1a198c1701c86c6031354ab80d8d5,
n 51 7 [0,1,5,54,7,2,14] 0x2fe92e4388380039fd4690e3ae039fcab92d8e8cc64b2af47e601cfec3603f8ebb1b0ccbba000caf0a56fc2023f4b008fc195e023f0a5820caf080caf28c23af46e866c174065783bb859585bda59ecadf385a582c85d0ceb90c85c2ceb82c31e3d4431c2dd0024f82cc68649df4300caf082cac2e208192eb66a92c0ecc0c039fceb8ec70de760675c06abaf555581bb50981b180c55eac6ab8c0c20371d42a82c0e20305d51,
n 51 8 [0,1,5,54,4,7,2] 0xe7f39851c873981cfec81cfec3000179213d86073fb200838519f8fd90a36364000bc567000002f28d8c5670002face15d8ace14616546e85670ba159c359c2159c047f59c047e2b3820e0073f88fad0d920efa188c0e7f64146ea8c31c01464b000bc859ef9c000bc29700519f87d0c567005182073fb3667623254f9db2073f88c146ea8d5600a328c7d4002f25828c4ea00a33182b382acee3159c30c7c0bcbcaa5e060b0918f,
n 51 7 [566,0,1,5,3,4,2] 0x235f94d8587e6c008d7e516131f8bee5d25b18d98c97d0d841e7e101e7e07d86ccd2c661b092ccdd0b182e9998c2c468792188c2f20b69bd8d9eda616360b0c78f510c70b76200e16105803c410364ec8c76c819180c29ea36a853818d80d56d7d35aac0faab8c0c20371d42a82c0e20305d51076e5ee786d7cde9b15bf86d853e9b2497bad5ff458943dd69e7a2c03cfeebb41e7e080f3f17b782cac865d704a790c3e1e03131d975c0fbe3b,
n 51 8 [0,1,5,3,4,167,2] 0x235ebbbaebe3f66ebbb75d8235ec8235ec300017cc761814690046bce61d5e439cc0a328757e92c3abb192c757ace15d8ace146164a368567086c2b39986c2b399ba159c2e8ace08d788fad0d91b9fa188c11af6546568600a32970000bc360017b4c000bc1d5dd7570c71d5c159c1567007159c11af66ccec4637ef3b6411af11a8c4cec01464ce0001786c002f0a70002f075775d5d563ab82b382acee3159c3077c2b63c6a9e060b0acdf]
def nb88 : Array Node := #[n 51 8 [205,0,1,5,3,4,2] 0x22ef618000be6d861177b211779cc01f7f21ce600fbfe83effa00fbf6307dfb1807df8243c2bb0090f1460090f08243c20090f3304879980243ccdd0048785d0090f08bbc461d6862308bbd90000bc9000bcb60005e007dfba07df863807df80121e08121e00e0121e1177b3667623368f9db2117788c0002f4d8005e480017801f7ee81f7eab00fbf00243c10243dc60121e1585e159feeb0586e77851cf76428c7bb2518d8007df80000121e330243c10090f0a352e7b146eb3d85189aa14699d5,
n 51 7 [166,0,5,3,4,2] 0x66788c0ccf217000333c46017be0060f292c00c1ec64b0060f00333c460667aec017bed0d802f7c0386c017bed74017be1740183c00ccf118199e02e003788c1461b518d3bec36003078a01ef94c14668028c1001bd760000c1f29c2c36129dec362538007be2807bee8000307817be084a789ac253859ac4a7,
n 51 8 [0,1,5,3,4,2,262] 0x3b7019bc0a34801db8cb836baedb5ce5c6d73b70217c01b5d7637b81c7e92c1c75192c1c73b7deed0dee15d8deedaebb0dee10d86f760e1b1bdc1c70dee1746f73b72b5eff801db94b836baedb5c0dc6d70519256f65b198bc901c77471c31c1c706f705bdcac2c6f73b713a801db933836b81bb6baec6d705186d4648cc5e1b01c77471d560e3837b82deee31bdc2f83c352bc560b0be1f,
n 51 7 [0,1,5,3,4,427,2] 0x13dfa72f179459cbf598b01e3fa3ecf7559e2c943fe92d8c6cc64be86c22b7f082b7f003ec115bf8415bf84366696330d849666e858c174ccc6162343c90c4616ca18245e05d70ae4369bd8d9eda616360b0c78f510c70b76200e16105803c410364ec8c76c8188cec2605d701f7c0c29ea36a853818d80d56d7d35aac0faab8c0c20371d42a82c0e20305d51,
n 51 8 [99,0,1,5,3,4,2] 0x1b5d96d7618036bb2dae000f8b00007f4960000f3f1f92c0003c0cde1033784019bdb5c0cde483f0033784360066f60e1b0066f0000f0033785d0066f06d765b5c4636b82c3e5b0eb7b2d82c3e480001ee8001e18e0001e00337820337958580337836b88db5d91b5c161f24deff50da267ea482c3e1b00003dd0003d560001e00337820337b8c019bc331fc29bbc560b0bddf0edc0161f0d875af7bc360b0f9236b800003378000007bac160129e006f52e0b7590c00df66030eb13018eb,
n 51 7 [96,0,1,5,3,54,4,2] 0x1391cebbcdde453a453a7b93ceea52fa2873760a45384de84c385e4bb82d269c860b21a217105c405bfc81800fe9032ae03036781f4b1f8c0c2dc2c0c19c478790dcda7cb800de55e43f643f583858385ec2dec2d5,
n 51 8 [0,1,5,3,54,4,2,14] 0x2f001b5c0002f2ae006f139ef469ee006f76e55e8c4c6d761ed73971eec30002f4d800bd31ccba6fbddfb21c83a43f7790fd20ee9cbc87c3487397ee1bbddfa7770017f772427f5360dce1dce160e25cc1f73b070897077384dce51870c14c760f3660e98e14d8077706e70b2b0b7beb3d95bd85f582c85d0f0c8642e16c30002f9b3d95bd85a6c0093e0b2b0b433eb790c31e3d4431c2dd1b9c20b2b0b882065b6f03ad9aa394fa81d9818daf863b28779d81b0c000be6d51fe7d40d3750981a67018abd499c0d56d7d35aac0faab8c0c20371d42a82c0e20305d51,
n 51 9 [0,1,5,3,54,4,2] 0x36bb0c005f36c9fabe6d86daecb6baefad7f3ecd19263d76daec8005e1ba35fd7934648cf0d8005e4b6b9cc083c87398107e92c0839fa7c96083800970aec04b9fa3d76025c21b012ec1c3604b80020e004bb6b88fad0d93cefa188db5d9000bcb7d6f649ea3decb6001792014ba8c9a3e17d686bfbf4301077441c31c10700970425ce2be1604bb6bb2705f3b119c8bced96d7118005e4a10fea1b3557d49000bc36eb5fe7d5464cea3232f81bad7fbf501077441d56083804b8212ee3025c09bbc0637cb01e060b01c1f,
n 51 6 [0,1,5,184,4,2,16] 0xc8dd5f986dcc75c5ab0f78b0d724538dd5826612cfd182330b41330b441643058db672182c860b8d5b5963b58edac538d8a71b03358ec216e171067,
n 51 7 [0,1,5,3,184,4,2] 0xdb0e6f29b618db23dd76edf276ebb1eec8f5bc29c121e1bace14e359f0dd59cc03b7969fce75795592c03b7afe3c97561b002baec196f9461c821b334b1986c24b33196fb427ecf0465be1333f5f8cd56a3055601dbc2c468792188c2f20b69bd8d9eda616364306b7c2c08de0b018bd0c1a6f0076fab44be5f10b55c401c2c20b007882d6c9d918ed96b119d853b58d9ac29cec6c76259fb58493cd605e79d8361e015cd6ab00ede065be08cb7dc6d613582cb3446782dad1,
n 51 5 [0,1,5,7,154,16] 0x19798a11c3614e3781c108e6945bc23611b70b442e20b885a217105c402be3b08e034b3ae29c6c538ec216e171067,
n 51 6 [0,1,5,3,7,2,154] 0x19485386d363611c83f9823dd95d3c238a6945bc136d7a0c6c236f81c108f105a24305a20b442e20b880d2c96bf763b22ff8a71b14e3600af898ec216e171067,
n 51 6 [0,1,5,3,4,154,16] 0x19bb20e369b0d8538d8ae7161af1636574f1b3304ccd1ee78233099826616885c41688db6705a217105c6ec7645c0600b78a71b14e360847898ec216e171067,
n 51 7 [0,1,5,3,4,2,154] 0x45f376e8e36043f8a71c3f853b738d8777e0075f769b1c0fcd8daeca76f5641d5676e5107003afbb459953e2cabb0381f1b319f2bc2394361163fb4038705760b1fc075ebb00ebc10d99cd8cc3614d99ba1282e998b103d7c2c0afe0b00dfe20c77801d7dd90cf25e8617760b69bd8d9eda616360b163d4450b76200e16105803c4105d70001d784c76bb0075e0703e1b1c0f8539d8d8eca611704cec5001c38ec1611704ced1,
n 51 7 [84,0,1,3,4,2,6] 0xe4f146331b086c66097bc00ebf6dfdc4bde49c6db6507a66e82519801d7ed8007f464dcadb025ef0da8c23943710070b082c01e2085b6d0eec86db0bbb05b4dec6cf6d30b1b058b1ea2285ba4470070f75d7677b63b5ddd76d812f786c4bde14e76363b29845c133b28ec162fdfc133b44067e036780097bc00ebdb603af5d8f76d9effc29c4b8d84b8538f7fc3671d5615c5a3559c7179b82c049f10093c17cdd10387,
n 51 6 [84,0,1,5,7,2,16] 0x3228470da2c6f038211c275e8c23611b70b44164305a217105c402be3b08e9d7f1d9d714e3629c7610b70b88339f708ef34b3ae574f4b24538d9a516f085c42e203]
def nb89 : Array Node := #[n 51 7 [84,0,1,5,3,7,2] 0xd8ebcde5363ae36c8471d700ede4b7f1d708ec8023fe15d8260f28c2c803bc3619b04360983ccc4c1f81c211c1130784cc11c2c468792188c2f20b69c46d169858d82c11e24faf4411c03b7c401c2c20b00788245ff64ec8c76c917fc4628c374614e761b0076f04703b78993dfcec11c004ce3b058bedf28df82ced14b5d9667caf5da5b2095f0a7001307803b784725d9f990704704c1e0023fe4b0581fbe203f782d2d10267,
n 51 7 [84,0,1,5,3,4,2,16] 0x191b4d86dcc75c5738b1af16364b7f1b330466e74608cc26609985a20b2182c6db382d10b882e2263b22e79cec016f14e3629c7716263b085b85c419cfb9db9571eee6654f7324538d9078b2d3fc59a3dcf085c42e203,
n 51 8 [84,0,1,5,3,4,2] 0x1d7b0c023ff36c300ebd900ebce6076f8b64f87f167300ebd90047fc3608ff9f0bc2381dbca1b0727857600e4f3e0faec01c9e10d80393ccc3600e4f337401c9e1740393c03af119e8bd0d93cafa188c03af64011ff0d823fed3011ff01dbc53617c5d34ffc4501dbdd00393c10393c01c0393c03af644cec462676c8075e230047fc3608ff8538072780ede530b32c0f94c076f14000267044df0376f13375782c0887c03af5d859afd7d7601d7b2023fe0001c9e03b7aac2cd883eab01dbc500e4f00011ffb3e8e0b0b3017f82c0887c0267,
n 51 7 [0,1,5,3,4,2,629] 0x15f20ddd1d2043fe98e8fda6dce937079242f360dd3642e90372ba728c720e18ee9c639441c0197c1ba2dd3c5941b8a4b63498c9652424bbf6807302f80392efc0384cc9e081b84bbf032f81b850b821b3348cc36124cdd094174cc588a95e8616ff2180b3f1099fa206e0ae4303700cbe0f7be49ef7da71490c58f51150dd88038870843803c41a8207e06058f018063f505f3c0197c1b8eeccec0c1b80c9a8daa4818d80ca6d653594c0caab8c0c20371d42aa4c0e20349d51,
n 51 7 [0,271,1,3,4,2,6] 0x157e9198d84363348200cbf06fee4bdf24e941941e99ba0946600cbf06001fba726e5831496c693192ca4c401d0c243007885103743832181bc506097be492f7da71490c58f51150dd01678039f17c13e2780380a7c10065f418197c0dc7ba0c7f7ed312e9097698ad3c90e9c574e18e00e9eae303080dc75040d06760dc76830306e0326a36a9206360329b594d653032aa9303880d2758aa015781f37018055f5737,
n 51 8 [0,271,1,5,3,4,2] 0x197d86011ef9b6180cbec80cbe73052f16730197d90047bc9047bc9655ef2920abf0aec0157e7c6f5d802afc21b0055f9986c0157e66e802afc2e8055f80cbe230ae86c857431180cbec8023de4823ded300abf029774a5c5157bdd002afc102afc01c02afc065f0370b370bf81b80cbec808f7800055f814b8a52e18e0000014b800cbec8599db2032f88c011ef0d823de4808f7814b8a52e53157bc5002afc102afdc60157e10a3e166069308c0f0851f2cc0cb30308c0f,
n 51 8 [631,0,1,5,3,4,2] 0x547d86013df98ec30547d90547ce6229f8b642b1ae0a8fb2009ef96c13df2b08e229f296c14fed5d8053f8ad7600a7f686c014fe661b0053fb5d0053fb0774029fc151f118ad90acbb82a3ec8027be1b04f7cb6027be114f8a15c42b88453ee8014fe33029fcd00a7f01588c56c82a3e23004f7c3609ef96c04f7c05628aca6114f8a0053f8cc0a7f34029fc2a63c0056882a3ebb15b22b5d82a3ec809ef800053f8453ee8ac515ba114f8a0053f9a053f8cc02b0b0bf3f2b017faa05699d50bf4f,
n 51 7 [101,0,1,3,4,6] 0x3ec6600bde333812bf9f651237f4667df448de519804afe1b3ed8c48de50dbec01c01f6330095fc3612bfb4c01f6ebec5091bdd13ab200fb19804afe1b095fc29c01f6289b594c246f14306bc2e8bc4c0c1617e5e000bde003338002f7803ec57dba12378b75e0c16167b60b05980c33c3eebc180d663b,
n 51 8 [0,1,3,4,53,2,6] 0x4b80cce103800333d1936fd99d76333a8c66081c6c661038333aed99d03d07199c0097fb29838843fa33fbe9838843ca3306675db33d1d57028ca210fe8e3947d10879471c081c3651b18843ca1b518038028c660ccebb667037199d4657100519f1be2040e1b207698028dd518a1087ba27513a8028c660cce06eccebb199c38700519f07cec081c3640e14e00a3144daca610878a13cde137be26060b09f3f,
n 51 7 [0,1,5,53,7,2,16] 0xeae36638b19700080fa8d16730203e7dcc697464b319f7a3f30101f39afc7c022f4b399070d80034bccda93f81c0a1ec60287834bc047e66c63306979980d2f28ccce7461b338b1986c06978000be16638f5a2630beb0b0101f73218dd3d0c2dcc16d388da2d30b0dc45616960b1f78a5a200e16660b00788cc0c4c0dad8cd62789c0d8c063ce76e63b1e7037301853d46d50a7030d8012fc064b3b25bf9d806979980c4c0ea66a82c0e20305d51,
n 51 7 [101,0,1,5,3,7,2] 0xd9ce6f29b3980101f64203e736364000bf331187998230f03ec366736330d8230f331187e070287b180a1e230f011f9998c2c468792188c2f20b69c46d169858d82cc712b9fa2630263f10070b3305803c46606c9d918ed9032301853d46d50a7030d8098fb19ac4f138198c08c3ccc06260753354160710182ea8802e7c7aff0d8008c3c8398d664b318131f4b1980005f92c165689f7058b301a59d92c07663b,
n 51 8 [0,1,5,3,53,7,2] 0x80f9cc28e639cc028ce75ec851a5b23ab800ace080f9cc3ab9307ce6080fb200cba8c961d5d8c963abd67335d8ace14666ca8c36159ccc362b3832e159cceb3e070ace050face023f159c101f11f5a1b23e1f43118203ec828c36a369828cae200a32583ab959fe2eae631d5c159c66ace00e2b38203ecd99d88ca27e76c8203e2305186d4614e0a3258028cf85e760eae63757219fe271d5c56700518cc0b43c2affca7de060b0920f,
n 51 8 [225,0,1,5,3,4,2] 0xdb7b0c0357f31d860db7b20db79cc3abc59cc1b6f6401e3c75706afc963ab81e3c2bb0078f1460078f086c00f1e661b003c79981e3c2cde0078f081e3c200f1e0db788fad0d93cb7a188c1b6f6401abf0d8357ed301abf075745bab8a3ab800f1e080f1e00e00f1e0db7b216676c836de23006afc360d5f85380d5f83ab8aeae531d5c0078f04078f71803c78490f8598182c2707c28ddbb21463dd91d5c0001e3ca3e8000f1e080f1e330078f0a32b4428d4ba214699cd628d666b,
n 51 7 [95,0,1,5,3,4,53,2] 0x372306e46364685c6c92918d71431c53194cc8c1b999a36666dc63946394097f230b3ee0b0307858d9b3b8b942c0385913818ec0cec063b5406528ea80d501d597323b35d73ef31c6e638dbb16560e66c1ccd16b036b03,
n 51 8 [0,1,5,3,4,53,2,16] 0x7573ef75caddbd19dbdd776e7de8cac66739e673971ee731b002f8dcc732e98e005f98e3665c3672f31dcd31ce5c6ce66f700199c1d5e2fabc5c8720e90fd5e43c590745f578b3ab8017fab9307e2c3667bdccd83897307deec1ccc4b8cf7b999bdca33339800017c1bdccd21d83c5983a4399a2c2cf8fe171eb446d9f10beb0b199dcc864d3f430b73445616a5c163ef12970b69bd8d9eda6161b1d5e2d12bf7c42d1710070b3305803c466062606d7666b136b03b3018f39db98ec79c0ce6004bf0189819d9f0fc7614f51b5429c0c363abc59ac4dac0d1637b9980c4c0ea66a82c0e20305d51,
n 51 7 [196,1,5,3,4,2] 0x317d900b8f000317d90317c79d75d9001b3c9010fc9600d9e0062fb2062faec0171ed0d802e3ccc3600b8f6ba00b8fe375f628e0062fb2062f80baebb20036792021f96c0146ea8c51c14668028dc6bae06e0000036792021f86c01b3e2381ba111dadd111c00b8f340b8f198447a9ec223819ec447]
def nb90 : Array Node := #[n 51 8 [0,1,5,3,4,2,261] 0x9ee02f7827b810fe00ccebb1b9c0a328027b8838333aed99ce5c66702070d946c650af286d3df73b437399aec6e76675d8dce10386e7330d86e73374373b07746e74f72b88027b94b8333aed99c0dc66702070d903b4c0146ea8c5142bdd06e719b738038dce9ee26b89f004f726706670376675d8cce040e1b2070a700518a26d653142bc506e719b7389818dce17dde17dfe26060b0bf0f,
n 51 7 [0,1,5,3,616,4,2] 0xd9cbcde53672e36c9c6fce60f3f64151e732497b2436f0d8243d360008d7b211af39f72e92d8c6cc64be86c0edc2250f08250f3ec0005d71287b425b4f044a1e104a1e66e858c174ccc6162343c90c4617905b4dec6cf6d30b1b218ac0bae04a785863c7a886385bb10070b082c01e2081b276463b640c8c0614f51b5429c0c6c76063f8175c8b8ed56d7d35aac0faab8c0c20371d42a82c0e20305d51,
n 51 8 [101,0,1,5,3,4,2] 0xccecb33802fe6c0199d9667398cce0005f86c00bf39d7b184c7ca1b02f799817bccc017bd99c0bde4dbf005ef000bf002f79986c00bde66e8017bd83ba00bde0ccecb3388c6670002fc36005fb4c002fc131f14de1f174d41f114131f74005ef1980bde00e00bde0cce23667646670002fc36005f8538005f8263e530b36b298263e2800bde33017bc4c0c017bc2d0bc2d0fc4c0c161689e0027b80002f78263ee859ad17dd04c7c5005ef00000bfbafd60b0b32b0582cc0600fbf75d3380d663b,
n 51 9 [0,1,5,3,4,53,2] 0x333aeecd677ecd192b7d76ccecb33b0c0cbcc761b33b204b83339cfabc5b27cef8b39b33b346559e797abf441e8fa48cfef57288380cb86c65cf9bec7d5ca1b12e66bb012e7ccf5d812e000cb80097337404bb0774097667119e97d0d93cf7a188d99d959acd7e2a329751933bc2d66b3ff880cb86c65da60cbbab8a5fbf8ba688f88aeaee804b8cc25c01c09766766ccec46723f3b6599c460133a8c8d3e076676b41f3b01970d8cb853832eeae53b36b1500ded65375714025c6612e596f03025c0753c081bcdf5e060b0199f,
n 51 6 [633,74,0,1,3,4,6] 0x1213305d152f300e0b085a56c17d285d422dd2a8da99451c2d9753453a453a6acb5650b430b430180708070ada56d25e97a885c1e5d72db683db,
n 51 7 [74,0,1,634,3,4,2,6] 0x23484cc9831272ba2c1937152f300e100e18359d7c1809fd6d2b692f4bd00e0b085c1ed82d2b60be942d1a845bd76e0ea9546d4ca51d565aacba9b07b707b629d229d3565ab2b9b858093da65e03,
n 51 7 [635,74,0,1,3,4,2,6] 0x11a42664c189395d160c9b8a97980705842e0f6c1695b05f4a17508b7aedc1d52a8da99451c2d97571c1edc1ed8a748a74d596aca08af0be6e3b00e100e1db83db835b4ada4bd2f51cbae5d4024f,
n 51 6 [0,1,122,4,6,16] 0xcd5600927c1c0f4fda40124fd592331b086c669047baac9bed89baac7bed8997e09373313704213e331f64fd853937242db71ab45b616ab880385841600f1042cb6f693d96c2d2432a6bc2c9b82c399f43137aaadaf6cd6abaedaae303ec122379351b549223786ea59cfb5937358b39f526ea82f2e2cb05d51,
n 51 7 [0,1,3,122,4,2,6] 0x381e9198d84363348201fff06feff649d283265f8223bf198abfc1084f8cc7ba0c0cdedbdee831eedb1f64fd8538fb06accd5608020f00fff4183ffc041e7d2fab835592c0107fd92eac90057880385841600f1042db68706436d85c182cb6f693d96c2d2432ce3c2c763e0b0ef3d0ca79f0020fab44cfdf10b55d5c60fb001ffedb07ffa0eadb38679351b549386786ea1f4fb59393cd62377d4069f00ae6b558041ea82f2e2cb05d51,
n 51 6 [74,0,1,122,4,6,16] 0x2ac133492c9099845abdb09984cc53a453a42d10b882d148d384e3c164deacd6a845ba551ba9ad58833d5edd5edb8c53a453a47d3f0b885c4446f,
n 51 7 [74,0,1,3,122,4,2,6] 0x469099930624e133099c1edc1ed8a748a7485566757067d5f55a52eac5882d12182d269c860b21a217508b7aedc1d52a8dd4d6a9ad58833b8e0f6e0f6c53a453a47d3fab0ae020f0b885c4b37f,
n 51 6 [0,1,3,222,6,14] 0x853801a0f0b23c7b853927db1270a7000009801a0f14e283d337412998bf65ab24eabfbab289385b6dec539edb61629d10070b082c01e2144848f0b24e0b0c9fe224e162c7a88a16e8683c29c00d07b6ea036780000387a94daca6b29d4aa82f2e2cb05d51,
n 51 7 [0,1,3,4,222,2,6] 0xb23cb5fe3314d7822a4f198b6fc11ee8302f7b6f73a0c7bb6fec6629c214e33003be03a7e830e9f8077cf09e29d06022e507a66e8251980e9fc18007ff64dcb062fd96ace3aafeeaca38e003be14efb632853c401c2c20b00788216db438321b6c2e0d12143c2c483e0b0cb3e215a7800ef8a73d96abdec2c5382c58f51142dda80d9e070e0074fdb61d3f41d5b60077ea59b7800077c26a853801dfa94daca6b29d4aa82f2e2cb05d51,
n 51 7 [74,0,73,1,3,4,2,6] 0x1cd2133260c49cae8b064dc54bce2144f183db45234e547a00fb707b707a69d348c728c7282ea116f5db83aa551b5328a3c9c433aa08af1c5fd5c707b707b629d229d3565ab28223c214f0223c214fe6e03,
n 51 7 [79,74,0,1,3,4,2,6] 0x4690d930624e57458326e2a5e6480f00e8c1eda291a72a3dabeebb70754aa36a651479388339b07b707b629d229d3565ab285dbc0d8f880c183db83db1b48da7a5e942c10ff09d79b8363c2ede08af,
n 51 7 [74,0,1,3,4,6,16] 0xcd06102078283330103d3f694b8325fda5a60c9198d843633482009fc7d824dccc4dc10041e4dc960083fec964dc90b6dc60d16d85a0e200e16105803c410b2dbda4f65b0b240083c9ba255ff88589bd506d7b66b41d76d513a803ec6d525859e1b0020f26e6b136ba93754179716582ea899dbd07bdf6dbdd067d8f6d82607d93f614e01af240083c4dc041e7d5f3e979c7137091f82c495f1092bc16123f4402fcf]
def nb91 : Array Node := #[n 51 7 [74,0,1,3,4,6,14] 0xa0ccc081e334184040f004fe3ec6649c224e33004e0cc7f6c6583141e99ba09466003be24efb63289385b6dee0cf6db0b834401c2c20b007882003be49cf64f6f7b0b24e0b163d4450b7623a0ebb6aa0e23b6ea0367801c389384ea0077ea536b29aca752aa0bcb8b2c1754567de83dcfb6dce834927b6c067e03678001df127599e13c0fb17ed56008f14201e0b0b17c4162f058403d10387,
n 51 8 [74,0,1,3,4,2,6] 0x207fda46601df1b07ec6c6601df4820013fa0c027f3a6f9270027ffb282020fe8cfefa08083ca330009fd06013f9d33c9b8013f803be4b0107b193f6c64b01079493a5fc401df60bec01ce95f1040027f41804fedb0027f0045cd69ef65b0077c90083c52ea7c5d33cfc450083dd13a89d43877d898b70009fdb6013fa0c009fc01df244ea1b13a9200ef86c020f299176b144daca601078a0717e021fe27960b008af0009a0c0103c027f418013f803be14e45ca2fe4d9ad2bc29c01df24020f5591728ef8ab49f52f7aac020f15691fcdc16021feb47f012782c022bc0387,
n 51 7 [344,0,1,3,2,6] 0x433c0fb29533fa69f7d2a6794d0017fd0602fffd93707d9a00fb71800bfe83017fdb6bae8307dbafb1454cf7404c0c66027519800bfedb017fd06baedb0136b1404c0c50d25f0c43f013aa201c3809a466000d1e02ffa0c017fc04d2c501348a026b68809a5102d1f09aa130184d5,
n 51 8 [0,1,3,4,2,6,386] 0xe1c01322478096e009ad2fc5a3e920704d21320713489a404c6c4cdb8b47d26835ba0c1324e07d94002638e7d94709fd34fbe8e13ca6835ba0dadfec9b8d6e168f92c709ec6484c960132b88004c02af7d9a00fb71835ba0daddb6001324265b007dbafb14384f7413a848a781307d898b706b76db5ba0c6b70b47c90986c264803ec501303141ec7c248fc04ced1,
n 51 8 [337,0,1,3,4,2,6] 0x1f070e91983871b198e0fd2082f3a0d79dc392703eca216fe8ccfb30e216f28cc179d06bcff64dc5e70e0fc96216f6324e1c96216f292fb007007d820bce835e76d8bce070e49c396c01f6ebec5085bdd111c038705e76daf3a0c5e703870d9c39200fb15f653085bc50a67f0470f13030581c87b87d6ee1da0bcee1c843e01c1f9270e1b38724383f0d842de530e1df653070fcdd260e1c049e93070e027f70f50390f,
n 51 7 [0,1,3,310,4,2,6] 0x200f49838db43660e93406dfd061324e94188dfc111df9a2aff04223e68f76d819bd07bddb600992261b1f60f5ae8200efc06dfe0c003f01df937ec1ba4b0077e264be9202af1342c20b362085b6d0e0c86db0b830596ded27b2d85a41694f1131fa22b0b38c782c31e3d4431c2dd044704ea080dbfb6c36fe83ab6d079e4d46d525079e1ba833fed627cf358395e000efdd02aea82f2e2cb05d51,
n 51 7 [80,0,73,1,3,4,2,6] 0x653c66dc9831272ba2c1937152f38bee307b68a469ca8f4ddb83db83d34e9a4639463941745f8d5db83aa551b5328a3c9c433aa1f2f0e67d41db83db831b48da7a5e9422fe2b8f370363c111e03,
n 51 7 [79,80,0,1,3,4,2,6] 0x17486c9831272ba2c1937152f34aed460f6d148d3951ea476abb70754aa36a65147938833803edc1edc18da46d3d2f4a38df4a7880dc707b707b63691b4f4bd2858673e88f504478115e0d8f,
n 51 7 [80,0,1,3,4,6,16] 0x6a0f8c09dee341b404ef489a52e0c962696983244d236d0d899b749a00cfc7db8c9bb44ddc600efc9b92c01df8992c9b9216db8c1a2db0b41c4d0be3059b1718596ded27b2d85920077e4dd12be7c42c4dea836bdb35a0eadb223827513a9d8fc9a8daa49d8fc360077e26e09d49baa0bcb8b2c17544fb1edbdef06deedb33b7a0c04fe261091fb401af0d8992261b00d79271c4dc1301df89b803bf0e7790c262b2180981848fd5,
n 51 8 [80,0,1,3,4,2,6] 0x4ef013489a404c6c4cdb810fd2680067e8304c938019ffd95c603bfe9bf7d7180efca680067e8300cfcea1e4dc00cfc043f2580efd8c90992c077e52510df135f6e37d9a74ff8b8c0033f418067edb000992132d8087e48077e29b0fe2e99ebe228077ee888e027513a80067edb00cfd060067e021f9209d413a8087e1b0136b1404ea280e67819cf809d5113013f898400033f418067edb0033f010fc361324261b010fc900efdd0135a67ba02602af218099590c0130301f2f,
n 51 6 [605,0,73,1,3,4,6] 0x4846dcae8a979c4289e291a72a3d374d3a6918e518e505f180c20636901954c0e4c063b019df1878c291b48da9954cb2719341b6e0d5033b,
n 51 7 [0,73,1,636,3,4,2,6] 0x19484db930624e57458326e2a5e7c61e30c1b38be0c053e91b48da9954cb10a278c1eda291a72a3d8a4e26edc1edc1e9a74d231ca31cae6e0be301840f6e0c0636901954c0d59301c4055e06b4df,
n 51 7 [630,0,73,1,3,4,2,6] 0xca426dc9831272ba2c1937152f388513c60f6d148d3951e803edc1edc1e9a74d231ca31ca43e301840f6e0c0636901954c0e4c06044781f37e30f1860f6e0f6d23691b532a9964e327100abd5,
n 51 6 [0,1,203,4,6,16] 0xcc31c01a9f015801a9f18e48cc6c21b19a411ee18e4de0c4dc31c7bc18ae1e093733137044fde331f64fdb4c9b921a9f0c700353e83880c1e01d3a25b7b49ecb71240097c44dc0012f0341b58c735a0c0c63aae303080dc75040c9a8daa48186ea468781937018651f526eaa4c0e20349d51,
n 51 7 [0,1,3,203,4,2,6] 0x34cf48cc6c21b19a4101acf837f7fb24e94195c3c111df8cc55fe089fbc663ddb6066f41ef76d8f7418fb27eda63ec118e6618e08012f01acf4186b3c025e673f18f0618e4b0025ff64b18e4802bc4060f03a700359e830d67b6e306896ded27b2dc490025f134d7c00025e2b4431c0097d5c606101b8ea081a0cef6c768303db019351b549030dd47acf0313e780c2d3fa85dbe0025e31cd65cbf6b0318eaa4c0e20349d51,
n 51 6 [0,1,3,120,6,14] 0x2d30046de14978f76992783127698f7831023c6649c224e33085f825fb280236fd3141e99ba094cc5fb28c724e18ff631ca24f169bdc19eda71834401c0fb0a265dfbd9273d885bf112729978b1ea2294cbdd0341d74d54181b4eae303080dc7504ecb4ef0324e030bbbcec49c0ca6d653594c0caaa4c0e20349d51]
def nb92 : Array Node := #[n 51 7 [0,1,3,4,120,2,6] 0xa4bc811e3314d7822a4f19842fc11eedb02f7a0f73b6c7ba0fec67a61698cc0137807c7a0c1f1e026f3a97e9a0c015ca0f4cdd04a3300f8f83000ffec9b960c5fb28c738e18ff631ca38e004ded37db195a7100707d800f8f4183e3db7183443fbf7b24df9ec414f88197d169bd8573db4c01379c07c58f5114e03eed5c606101b8ea081a0cef6c7683036d9d99d5e062d7f018611e761eff80137e9aa706fa81e980ca6d653594c0caaa4c0e20349d51,
n 51 6 [0,73,1,3,120,6,14] 0x8cc24e9c19984cc25318ae8a18e589ed10a2789ee2547ba707a70600e42678c728c728a65e06a81f18185b84efc0649c0ca28f260354075,
n 51 7 [0,73,1,3,4,120,2,6] 0xc8cc2661db83db8333099874e0cd79fa6495d160c9b8a18e298cb10a278c1eda27b44f712a3d007db83db832133f4c15c63946394b4ffe3030b7031d819d80c76a80ca28f260354075,
n 51 7 [0,73,1,3,4,6,16] 0x19a0c2047f0506015c192fed2d30648cc6c21b19a410053e3ec126e6626e08012f26e4b0025ff64b26e4ca76dc60d16dca741c4060f03a7896ded27b2dc490012f13715c40097ad47db7bde0dbddb6b50f4180b3c060f03ec9fb69806bc90012f1377599cfc01d381a0daf6cd68303db55c606101b8ea0819351b549030d800979373591e7dac0c9baa9303880d2758aa0e7781848fc060e77d4123f,
n 51 7 [0,73,1,3,4,6,14] 0xa0ccc08fe334184047f0053e3ec6649c224e33004de5fb2b1c198fed8cb06283d3374128cc009bc49df6c651278b6dee0cf6db8c1a2571007d9273d95bdc449cc21e2c7a88a610f74eadedbdcf06dcedb3aafa0c2b0004de24e026f35e79d4bc0fb17ec31c011e2805e7e0683aedaa83036dd5c606101b8ea080137927549b5f50324e0329b594d653032aa9303880d2758aa138f818403c06138fd4100f,
n 51 8 [0,73,1,3,4,2,6] 0x11ffed23301378d83f636330137a41000a7d06014f9f97c938014ffd9410097f467f7d04025e51980053e8300a7cbebe4dc00a7c026f25804bd8c9fb6325804bca495c4ae21d3becad1380053e8300a7db60053e013796c2bbd9256f65b009bc9004bc52b8ba57114012f740056db0047f00a7db60053e0137b4c2b901fc956dfad4bda601379200978638571f778bd6e21f0c7004bc500e9ce9ff571bec17db8ce95f5040029f6d8053e830029f009bc93f9fd436694fa92013786c0057453fb594c012f14045fc0853c56930088f0117f66d781b9bb327c0c02af0088f,
n 51 7 [392,0,1,4,2,6] 0x105f03efcc8afe3669f781c8affe66800dbe8301b7fec9380158582057104006df4180dbedb001bd06056f6f30560fb3401f60800dbedb01b7d060037b6c1f61b7dbcc457f0d8569f800ad100e9c0aca08001ff80dbe83006df02b637981595e604cbe2b44560b15a2056a6a815955,
n 51 8 [0,1,3,4,2,6,401] 0x74e01594bbc04d703ed2002b2073ed23a4f1b34fb1b1d27a4d061741b0bfd92700ad337e265f28e38565158e39594aca057d2b30e265f29a0c2e830ac9b8c2e1d2792c0ad8c96015c42d4fc1583ecad13830ba0d85db630b83ec902b0b24265f1456e8ac50997dd1589d400560127becd007d803830bb6d85d0630b83ec36fb243a4f0d80ac51594c265f14245fc005643,
n 51 8 [342,0,1,3,4,2,6] 0x4f03ed220bf1b04fb36e20bf4820b4e835a7fb24e2d3ba72820e9fa08b17ca3305a741ad3ba726e2d38417e4b074ec64b162f949129c03a705a741ad3b6c5a707d92fb2d8417e481d3ba74e283edc600fb04169db6b4e83169c1f61b7d92105f86c0e9c53a729858be282787853478ac16076dee9f0bba7682d3ba727ff80417e5b0e9df65b082fc90b17c53a774e9c50b17dd74e029f74f1074fcdd960e9c055ecb03b6f,
n 51 7 [0,1,3,4,293,2,6] 0x407e228f198a6bcd15278cc25be68f741817bdb7b9d063ddb7f6331b686c66010bc070be0dfdc085e49c6d0603ee5307eb5d30729a0385e83159372c18a565e9c774afa51c70042f1b3195b19436094e15c4660385e830e17b6e306882a3ef6241f3d83b9e0010bc3601f7163d4456d6fbb5340ccc066d46606833bdb1da0c0f6c0688f51387aa130333bf80c29ea36a853818d80ca6d653594c0caaa4c0e20349d51,
n 51 7 [79,0,1,3,4,6,14] 0xd41807027f803a0da027f802cf1f600e49da24e00e010bca56563833195b1960c52b2f5ae9598729a0085e49cc656c651278b6dee0cf6db8a0c94e15c4ae20085e24e15c449cb17e2c7a88a58bf740d075db550606dba9a0601c066d401c010bc93aa4d7fa819270194daca6b29819554981c40693aa2755f41ee7db6e7419d5bdb6029f2b08403da40e24e15810bc49c02178023dd2b14add00478a2b0b0807c4162f1dc4703098ec2c5e03,
n 51 8 [79,0,1,3,4,2,6] 0x13ffed200e042f1b37ec6c01c085e934002cf418059e759f24e05652b2815f4acc380f7ca680059e830ac9b801678085e4b02b632580f7ca4894e05712b880059e8300b3db60059e056f64815c4900f7c50ae215c403df7510df535f600efb34e97f5007000b3db60167a0c00b3c042f24e9df50d9a2bea48085e1b0158a2b29807be281c6f800ad12b014f95840002cf6d8059e83002cf010bc36056b54f0d8085e4807bee8ac515ba01ef8a158580bb7958093c76056263b00d8f,
n 51 7 [0,1,4,7,6,16] 0x71c034bc01c70b5c0006bc1f60becd02c1f7d9a2b318006bd2cc6001af4b19800d7bec660035e005616630b07d06160f98cac2d065713401f6083ec4dcae2571007d92c01af2b7ce0035e2606830b07cc6160fa0c566313a9a00fb041f626e27513a803ec77df5006bc960035e1575e08ebe26060b0939f,
n 51 7 [0,1,3,7,6,14] 0x40e0195e010385ae00011e0fb05f6681607becd0992c0011ec64b00047b1820011efb040023c0026db0b03c961607b6c264b2b89a00fb041f624e5712b8803ec7a1f10023cc60011e26064b0b03db6160792c4c0db62753401f6083ec49c4ea275007d98c008f13c4e0011e0ac1e16abe26060b0a0ef,
n 51 7 [0,1,3,4,6,158] 0x7fe830000ffc25c03ff01abc0035e9633000d792719800d7807fe039780023d8c100047937040011e4dc960008f632580047807fedb0000ffd065713401f6080035e4b006bcadf3800d780011e26e004798c0023c03ff4180007fedb13a9a00fb04001af127006bc960035e0004798c008f13c4e0011e1645e1647e26060b0c0bf,
n 51 8 [0,1,3,4,7,2,6] 0x2b383ec17d9afb05f66816ba0cb5fec7b5e16ba074b19840efb19840e05ae832d740e522f0b5c00e3b1820e3bec1071c0b5d065ae71c881e16b80040e00e395c4d007d8205ae832d76d85ae0fb1eefc4ae2571007d92c81cadf3840e038e3f0f88e398c1c713a9a00fb040b5db65ae830b5c1f6337fa89d44ea00fb22a7d481c9610380e398c71c4f13838e0af5e0821e26060b0c76f]
def nb93 : Array Node := #[n 51 7 [141,0,1,4,6,16] 0x71c25fbc01c700ffcc60007fe07da449be3609f63624df48201ff8a0001ffa0cae2571007d820fb24adecb6126f9201ff94c0003ff15f6e3007d820fb0dbec90937c36163fe1641e2b058590f8002e780038e0126f86df64bec36126f921d38ad10fb26e887d89aa1f64dd5,
n 51 7 [140,0,1,3,4,6] 0x6bd23300a1f8d8cc050fc1afec608035fc9b8200d7f26e0d7f08278035fd8c1afec601afe0253815c410050fc9050fcb60287e006bf89b81afe6300d7f13a9a00fb040143f0d8287e480a1f801afe63035fc4f13806bf84c7f85eaf898182c2f23cad63de080006bf801ff8006bf80003578ad13efb60b15a27de0c1657b63b0980c263b3efb603,
n 51 8 [0,1,3,4,6,16] 0x1c71bdc01c7159d4fd201af4b41807fe3daf4b00d7a507f6919806bc6cdfb1b19806bd2681ee071cfa9e081c726e081c726e4b038e440f25838e5616db00ffd0601ffb6cac2d06571343a72b0b34bebf10401af2d9017dec92b7b2d8035e480e389b8e3950be20e38ad0601ffb6c03ff418adb6750fa9afb05f669d33ea08035e49157ea1b277fd49006bc36038e26e38e45af6b071c073bc092bc560b0123f,
n 51 7 [637,0,1,3,4,2,6] 0x5bbd2331b086c6690401a7e0dfddc39274a0ca0f4cdd04a330069f83000fc041e4dcb06292d8d26325949880385841600f1042db68706436d85c182cb6f693d96c2d20b163d4450b76ae30070e00d3edb034fa0eadb3ae79351b5493ae786c0083c50107aaea554179716582ea887cbdc67fcf04c3dee304578200d3edb034fa0ceb7edb0e1c970e14e81c91f4faac46fe283ffd562edf179b82c049f10093c17cdd10387,
n 51 5 [638,0,153,3,4,6] 0x34e136e0f461fa69de6d05a4cd3e982d2617c6030818d9a701f6ac0c2c0c19f8c3c6134e3669c6eafb57d442e0d5033b,
n 51 6 [0,153,639,3,4,2,6] 0xbb9a709b71a7831270f461fb064ddd34ef3e30f1860d63bf06006f34e3669c6eafb57d682d2707b60b34fa60b4985a3c603081edc180c6cd380fb5606a8581867,
n 51 6 [640,0,153,3,4,2,6] 0x17734e136e34f0624e1e8c3f60c9bba69de7121a24344d39b38a62fc603081edc180c6cd380fb5607f5c0e3c61e30c1edc1ed9a71b34e3757dabe82d5,
n 51 7 [0,153,3,4,2,6] 0xbff81f669c437e3609f66dc437e69c1000f3d0601e7fd92707d820012fe820025e001e7a0c03cf009793700097f4960025e7df980097894e000025e001e7a0c03cf6d800de83086fda615dec69df6d3086fc69c0012f74012f0c707db8c01f6080079edb00f3d060037b6c1f61b7d8d38437e1b0004bdd004bd560025e0ebbeb1bf0345627e060b0837f,
n 51 7 [0,153,1,3,4,2,6] 0xbffa4663610d8cd20801e7c1bfbfd9271f60f4cdd040097801e7c18007e012f26fd837496004bdf7e7d2494e00e9c00f3d0603cf6d801bd0621bf2d815c2b10df920025ee804bc31c009785dbc060f000097801e7a0c079edb3af7a0d03b4c0aff6d340e49f7fc31c4ffee86b3c31c01d3d5c606101b8ea081a0cef6c768303db019351b549031b01aadafa6b5581ba1d77c05641bfaa015781f37018055f5737,
n 51 7 [166,0,3,4,2,6] 0xbdf03ecd388fbc6cd3ec6c47de69cd00333d060667fd92711f79a74180f7ca0800f7fa0801ef80199e830333c07be4dc007be525800f7d8c96007befb3401f6080199edb0333d060037b6c1f61b7d8d3847de1b000f7c500f7ca6129e2080001ef80199edb0333d060037b6c23ef0d84a77b0d847de34e001ef8a01efba007bf29e26b094e166b09b5f,
n 51 8 [0,1,3,4,2,6,262] 0x71df7b5c907e037b81f69127f8d9039f63624ff49039f69127f8d827d8d893fd20836ba0db5fec9381f6502aff7d8200e3836ba0db5ce3937038fd25838efb25838efb2b50f7803ed2f7eb17f2b895c401f60836ba0db5db636b83ec92b7b2d849fe480e3ba38e18e0fb13a803ed631f57db8c01f60836bb6db5d0636b83ec36fb2424ff0d80e3ba38eab071c2c67c2c6bc560b02aff,
n 51 8 [141,0,1,3,4,2,6] 0x10be07da4297e3609f63614bf482002e7a0c05cffb24e00b9e0e3bec1071c005cf4180b9e71cfa9e071ca4b038ec64b071cae2571007d82002e7a0c05cf6d802e783ec92b7b2d8297e480e39b13e238e283edc600fb04005cf6d80b9e83005cf07d86df648297e1b01c71471ca60e38399f839978ac16087be000e38042f80b9e83005cf052fc36fb25f61b052fc93efa087be1d38ad10fb1f77a21f626a87d9477d5,
n 51 7 [144,0,1,3,4,6] 0xdfaf4b1980537c938cc0537c011e504020dfd04020de52580837829be4b0106f2b89a00fb04014df25829be56f9c0537c0106f74106f14041bc0447013a8200a6f893829be4b014df0041bc5041bca6020de162de178de0275444d463e33000014df000072f003ff0138321809ed90c026a957830184d52afb603,
n 51 7 [142,0,1,3,6,14] 0x81c2f8bc020701a3c96000d1e07d94517fd199f7d145f9466034796c00068f25f600e00fb1983edd7d8a145fba034792000347b6c4ea275007d8cc1f6289b594c28bf142c53c2c57c4c0c161385e000ade0010380517eebec57dba145f8a1f656887d9274438709aa1f649d5,
n 51 8 [0,1,3,4,6,14] 0x81c6e70081c0f7040e736f19820724e33081c26735f28023d8d0603478f6bd8c011e541fd9410047f4dfbe82008f29a040e24e40e522f6300479449c26db01a3d060347b6c26833acfc4d7d82fb34fcbf104081c49c81c873ef61038011e28fd3e2e94cfe228011ee8981a0c068f6d80d1e8313036d89d4d0e1c4c0cd3a6fd41020712720729efd42070023ca6523f6b144daca600478a04e3e02c5e26060b0100f,
n 51 5 [641,148,1,3,4,6] 0xcc5b8db9477451c6c015f00e0b16e1637a60be9470b680c5b81b2c0651eac0c2c0c028f00e2dc038b714e3629c6ca3f4a3f419c2e0d5033b]
def nb94 : Array Node := #[n 51 6 [148,1,643,3,4,2,6] 0x20b8cc5b8db8dc18939477451e0c9b8a38d802be01c5b80716f06b1cf83bae29c6c538d947e947e807058b70b83db058de982fa51c2c19da0316e07b706036580ca3d581aa1606028f,
n 51 6 [644,148,1,3,4,2,6] 0x105c662dc6dc6e0c49ca3ba28f064dc51c6c015f00e0b16e1707b60b1bd305f4a385f18ed51dd49337ab28e58ff5c2ea01c5b80716fb707b707a637a63651fa51fa0ce03,
n 51 7 [148,1,3,4,2,6] 0xdaf83ec66001df1b19800ef80075e8300ebc03be49c0fb28e195fe8ccfb30e195f28e33000ebd0601d7fd9370caf947418003be1b3ec02be195f28e1b7d803803ec2dc003af418075edb5d7418003be1b0077da600fb75f628e0cafba22380000ef80075edb00ebd06baedb00077c3600ef853800ef832beab22ed628efb55832be28eb33fa82c1ce3d669e060b0737f,
n 51 7 [148,0,1,3,4,2,6] 0x6d7c7d8cc6c21b19801df003af837f700ef9271b41941e99ba094660075f06001ffd9372a0c0077c36fb08e50dc401c2c20b00788216db438321b6c2e0c16d37b1b3db4c2c6c162c7a88a16e911c01c3801d7b6c075e83baedb001df0d8077c29c00ef8657ca611704c32be28c92f0e71e098737f0f9780d9e0001df003af6d80ebd0675bf6d9effc29c4ebe1b0e9f8538f7fc3671d5615c5fb559c7179b82c049f10093c17cdd10387,
n 51 7 [196,1,3,4,2,6] 0x2e3c0087e9198010fc6c660087e0062fa0c0c5f021f92703eca38973fa69f7d12e79473400c5f41818bff64dc4b9e51d060021f92021f92c4b9e51c97d9a00fb718018be830317db6bae830010fc9010fcb600fb75f628e12e7bb11ea33000043f00317d06062fb6d75d060021f92021f86c010fc25cf74223b5ba111ea7b088e067b0a28f,
n 51 7 [0,673,1,3,4,2,6] 0x99fa4663610d8cd208032fc1bfb809bc93a506507a66e825198032fc18007ee9c9b960c525b1a4c64b29310070074e00cbe83032fb6e2830026f2404ded3892739f163d44539cfba176f0073e2f827c4f00704478200cbe83032fb6cebde831fdfb4c451e483e3da62b4f243a715d3863803a7ab8c0c20371d4103419ded8ed0607b60326a36a9206360329b594d653032aa9303880d2758aa015781f37018055f5737,
n 51 8 [0,1,3,4,2,6,261] 0x81df799c9b7e037381f6902a4f7d8cc0207066741b33a0724e07d9453bfd1c73efa29df28e39f6514eff4667df453be5198333a0d99fec9b8cce040e1b3ed8c53be50dbecae200fb5927c5f600e00fb198333a0d99db6333810386c81da600fb75f6283ec4d65de00fb597facc3c4ea275007d8cc199db6cce83199c081c3640e14e00fb144daca614ef8a1663e1665e26060b02a4f,
n 51 8 [142,0,1,3,4,2,6] 0x10fe0103bec66103800ade83015bd039cdbc0fb28457fa333efa115f28cc0056f4180adff64dc015bc081c9207258457ca4bec01c01f6330015bd0602b7b6c015bc081c92072d803edd7d8a08afba27513a803ec66002b7b6c056f41802b781039d23ea40e4803ec5136b29822be2839f7839ef898182c1cc3c002070087f015bd0600ade7d8d8022beebec57dba08af8a1f656887d901fd10e1c26a87d945fd5,
n 51 9 [0,1,3,4,2,6] 0x25d7c9e919a071b35497e363340e93403dd061ee745f24e07bac9fca09c7e9aa1ffe8271ca6807ba0c3dce87e4dc0f7207259c76324e85ec64b38e5252d1f135651e160aca7c2cd52dfc4100f74187bb6c0f72072da077dec9469fbd96c81c91c714d9bf174d13f11471dd6e9fd4d59578182b2bf0335659f50403ddb61ee8303dc81c93497d4366abfa9240e1b1c729a0f7dac54007b594c71c5002af0024f37df8182c737,
n 51 7 [0,1,5,3,122,4,2] 0x961cd91a6d869118df7d76066f11ef75da097c46003fe4807fc29ccb9201ffe2307ff9ceac8d564b0041e01ff25d59200575d81c0f07ffaec246086ccd2330d849330e07b427ecf04381e1333f5f8cd56a305560083c2c468776431185dd82cb6f693d96c2d24306b7c2c08de0b018bd0c1a6f0020fab44bd3f10b55c401c2c20b00788201ffe2307ffaeea23001ff1b549003ff512cfdac293e6b02f3ea0b77805735aac010780e07821c0f71d42a82f2e2cb05d51,
n 51 8 [74,0,1,5,3,4,2] 0x4fe23009fd8600013f88c027f398013f803be4b0107b1924ce4b0107949020785760081e013faec0081e10d80103ccc360040f33740081e1740103c0027f5d804fe230027f02672499cb600ef9201078a678f8ba7edf88a0107ba00207820207803802078004fe23009fd760081e04ce1b2672401df0d8041e5322ed6289b594c020f14000267038bf010ff13cb05804578013f80002078133924ce14e00ef920107aac2cd5d5eab0083c50040f000027fb3e8e0b0b3017f82c022bc0267,
n 51 7 [74,0,73,1,5,3,4,2] 0x9bb5072ddd57152f30b9c182330f412c6ec1ba291a72a3d88489c460deef4d3a6918e518e500e013f8417506f7754aa36a6528ea842de4e219d504578e2feacdd83714e914e9ab2d5978c029f08223c214f0223c214fe8e03,
n 51 7 [79,74,0,1,5,3,4,2] 0x9230e7291d57152f300e46831b48da7a5187025fc8d148d3951e8901e01e35234174aa36a6528eaa8d5883380bdd918a748a74d596acad00b3c0385dbc0d8f880eec8eec8c6d2369e97a50804fe01c2c10ff09d7a38363c2ede08af,
n 51 8 [74,0,1,5,3,4,2,6] 0x81e14691b00ef8da8c6d201df48013fdda6e8e8385197a020fea8fa5010794009feed174755cb76292d8d2632594900013f80081e01df0d8040fa30d8040f0107ba0103e8dd0081f13a3fc40a33a37a206e8776430370bbb0596ded27b2d85a4162c7a88a16e8040f0518040fa89d4146004fe06e027f5dd40dc03be4d46d52403be1ba94daca6b29d450081e0a30103d505e5c5960baa2009aec00081e28c9a30a7028c5a3559c714020780009ff9b82c049f10093c17cdd10387,
n 51 7 [0,1,5,3,310,4,2] 0x93979bca6ce5d2c8913c0dc0cdecef7037004c9130d99727a738bca2ce7dcba4b0077e264be9201575d8200f0dbfaedb93436c1d260e1b6a4d1007b429a4f04401e16b2fbcd743160bad458580ba1e48602e1790596ded27b2d85a41694f103a7a22b0b194f82c31e3d4431c2dd89a161059b10406dfc0dc36fecd40dcea9e4d46d524ea9e1ba8467ed604cf3581b5e000efdd01570200f04401e6d42a82f2e2cb05d51,
n 51 8 [80,0,1,5,3,4,2] 0x33f6413a0e00019fb2019f8f38019f8087e4b01dfb192132580efca4813bdabb004ef00cfd76004ef686c013bc261b00277b5d00277f1ba009de0019fb2019f80b8004c90996c043f2403bf14d8bf174cf7f11403bf74004ef71809de68027780067e06e019fb20067e021f9209d413a8087e1b0136b1404ea2800367809de68027780e67819cf809d510033f00004ef010fc361324261b010fc900efdd0135937ba01df8a009de00067e026032f218099590c0130301f2f]
def nb95 : Array Node := #[n 51 7 [80,0,73,1,5,3,4,2] 0x9ca8397235c54bcf8f306e348dbf4bd2c725dd148d3951ec547101706f9d34e9a463946395a019ff182c05bfcd52a8da99451d45f8d58867543e5e1ccfa837c837c8da46d3d2f4a100a7f8c22fe2b8f470363c111e03,
n 51 7 [79,80,0,1,5,3,4,2] 0x1205d41ca05eab8a979b40bc19a91b34bd691cbe05d148d3951e92bb624757817aa551b5328a3923b55883388c1b8171b48da7a5e94038059ed1c6fa53c406cdd8171b48da7a5e978c033f6858673e88f504478115e0d8f,
n 51 8 [80,0,1,5,3,4,2,6] 0x9de91348d810fc3626369021fa400cfd7613a0e1465e80effaa3e94077e50033fbb45d1d572dd8a4b63498c9652400067e00277810fc36013bc4c36013bc077ee804efa3740277c4ef7f1028cef5e881ba1dd90c0dc2eec165b7b49ecb6169058b1ea2285ba013bc146013bc88e09d44ea0067e06e033f5dd40dc087e4d46d524087e1ba94daca6b29d45044704c04ef54179716582ea88103c4c081e0f978081e06e0004ef40e1b13244c3681c938ee82746e9c71402778000cfc055e4304cac8602607cdd5,
n 51 7 [0,1,5,3,4,120,2] 0x1e1f81b817bd9dce06e003e3d907c7b0f4d9002b9ce2f28b399722807bca31c83863807bc639441c009bf4cc601ef632b4c2bb0525e0f8f5d87208a4bda667dbf198a4bccc26f2f05a6a319b4c013799ba1282e998a01f1ec83e3c0de3944428f7b0b7f9ec0adf884cfd169bd8573db4c0137800f7f511400000f781b2760dc76c8181b9d8391e0604df0180bbe760ed780137e9aa62dfa81e980ca6d653594c0caab8c0c20371d42aa4c0e20349d51,
n 51 8 [0,73,1,5,3,4,2] 0x14fb2014fb0c00029f64029f398014f804de4b052ec64b0097949023f8576008fe014faec008fe10d8011fccc360047f3374008fe174011fc0029f64029f0370047f009bcb615dec92b7b2d804de4814bba52e2800052e00053e00008fe0137b4c3ad64bed3009bc9029714a5c31c000002970000a7c0dc029f6400a7c026f24eaff50d98c7ea4804de1b029714a5ca600978a0023f82023fb8c011fc045fc0853c56930075ba3bac032f0088f,
n 51 8 [0,73,1,5,3,4,2,6] 0x8fe14691b01378da8c6d2026f48014fdda6e8e8385197a012fea8fa500979400a7eed174755cb76292d8d2632594900014f8008fe026f0d8047fa30d8047f0097ba011fe8dd008ff12b8828c00a7d76029f0378dda25b7b49ecb7124025e2c7a88a012f74023f828c023f805606e00047f1464d1b4c0a3168c31ce38a011fc00053e074f53bd7d40a33a37aabb3b06e3b5d81837019351b549031b0194daca6b29818a011fc146023faa9303880d2758aa015781f37018055f5737,
n 51 7 [0,1,5,3,4,293,2] 0x13d7aec0bde23dcebb292788c6d8736469b618d88c07dca72f16468b3972918a565e90774afa51070042f1b3195b19436d5d8203f0e17aeda466880fda6696df19880fccdaa1bf34366736330db66cd758394c1dd68a0385ebb0e1788e37688389ef6061f3d8193e0010bc3601f7163d4455a37ba0407e33101f9b1198180b9d918ec05c0c8c0688f503afaa130317c780c29ea36a853818d80ca6d653594c0caa9a06660336a66aa4c0e20349d51,
n 51 8 [79,0,1,5,3,4,2] 0xb3c46016790b800059e230aeab801678085e4b02b632580f7ca4813fdabb004ff00b3d76004ff686c009fe01c36004ff6ba009fe2b74013fc002cf5d8059e23002cf02b7b240ae24807be285710ae201efba000c1e027f9a009fe0016788c02cf017002cf010bc93ac7d43667cfa92021786c05628aca601ef8a0027f803809fe68027f81c6f800ad1002cf00004ff010bc36056b88f0d8085e4807bee8ac515ba01ef8a009fe00059e0158580bb79580bfc76056263b00d8f,
n 51 8 [79,0,1,5,3,4,2,6] 0x27f851a46c085e36a31b4810bd20059f769ba3a0e95d94acbd01efba57d280f7ca0059ebb15d572dd8a4b63498c9652400059e0027f810bc36013fe8c36013fc07bee804ff2b74027f929c2b895c400b3d7602cf0378dda25b7b49ecb712407be2c7a88a03df74129c2b009ff53bdfd40a33a3faabb3b06e3b5d81837019351b549031b0194daca6b29818a013fc146027faa9303880d2754408fe56047f05dbc047f5d80013fd0386c2ba30da0724e3ba56295ba71c5009fe0016781585f3788049e3b1301898ec049e03,
n 51 8 [0,1,5,3,4,6,16] 0x1c7001bdc5746900d7a5aec03ffa34b00d7a577f6939700d78d9cfec6ce5c035e93981ee0a33981c7aae73038f55c960e3a8c960e38ad7637b838e37b81ee000d786c6f75186c6f701c7458e3aab8dee561606e01ffaec03ff0372b0b5d95c4ae200a339828c92b7b2d8035e480e3aab8e394e3e20e38074edee561637b8ad7601ff81b807febb1581ba8c79c01467305186d4648035e1b01c75571c722e7b5838e37b80a31bdc073bc092bc560b0123f,
n 51 8 [141,0,1,5,3,4,2] 0x5cf5d80b9e72e0002e7aec05cf3981c7292c0e3b192c1c7042f8576010be02e7aec010be10d80217d8386c0217c1c70042f8410be10085f00173d7602e781b802e7828c92b7b2d8297e480e39aebe238e2838e0042f82042f95858042f800b9e06e02e7aec0173c1461b51920a5f86c071c51c729838e0042f82042fb8c0217c1ccfc1ccbc560b043df005cf000085f052fc36a325461b052fc90edc00217c000173c3a715a2146a5d10a3135428ecd5,
n 51 8 [0,1,5,3,4,6,14] 0x81c006e703dc146c3040f41d8610384e8ca008f635d80d1f46c6008f2aefeca72e008feb0fefa72e008f2b0c081d41ca36300479541c26bb1b9c2071b9c0f7002074d903a838dce0047ba373a8dd1b9c2606e0347aec068f03709aed4642e00a3618103a839039037dec0146ea8c50023dd1b9c0518dce2606bb01a3c0dc068f5d898181b89d44ea00a3618103a839039557ea00a3144daca600478a01c3b7389818dce04e3e02c5e26060b0100f,
n 51 8 [142,0,1,5,3,4,2] 0x15bd7602b7b0c00056f5d80ade72e00ade040e490392c22be52410fe66bb0087f015bd76010fe1038021fccc10fe660087f3374010fec1dd0087f0015bd7602b781b802b781039240e5b0051baa314115f740087f19810fe00e010fe002b781b80adebb0056f02073ad7d481c900518a26d6530457c50021fc66043f89818043f839f7839ef898182c1cc3c015bc00021fc4f700457dd518aa374115f14021fc00015bc28cad10a3eb4438709aa14699d5,
n 51 9 [0,1,5,3,4,2,6] 0x97a34ae0bd281c6c65e8c6c95be3681d232e01eebb0f73bf7d0703de8caaf8f29c7e883d1f4931fd38e510700f75d87b9a2feab81ee40e4b38ec64d1b192ce39490003dc00972070d80973e6786c0971c77404b9fa3dd025d393f1538fc54652ea3261785ae0fe2c50f8807baec3dc0dc0f72072d974bdec93d4fbd96c81c91c714b21f174d1bf11471dd009741778584b9c5bc2c0975c27d570bf551933a8c8d5e06b86faae1fea01ee06e1eebb03dc81c93a27d4366acfa9240e1b1c72998d7dac5432fb594c71c5009733878184b964fc0c097002af0024f37e78182c737,
n 51 8 [33,0,1,3,4,7,2] 0x16bb25ae73002d764b5d8616b800078016bb25ae730b5c00002fc00003c0b5d92d71185ae56165617d71eb895c4ae2fbeb0b0002fc96005f95be7000bf00003c7f3f10003cc60001e05ae232d7642d713031303b3ad9d44ea2757dd98180017e43bfa8017e4b000bf00003cc6000789e270000f0412f0438f1303058691f96bd67830acedaced0ace1ace10acedaced0ace6759ccc2b3b6b3b42b386b3842b38416159da0b0ace1018567680c567,
n 51 9 [33,0,1,3,4,2] 0xf7643dd86001eec87b9cc0f7002fc96000f6324f01ec64b000794900f7643dc4607b8017e5b3ddfbd92804f7b2d8017e48001e29b3be2ea0cbe228001ee807b88c3dd903dc00bf2518ff50d9ab7ea48017e1b0003ca687af6b150c3ed6530003c502fef0273f45178182c0947c3dc4bc18097686c04b9986c04bb5d012e17404b8416025da0b012e1018097680c097]
def nb96 : Array Node := #[n 51 7 [0,1,5,3,4,2,294] 0xabe4f3ba38d8681e96387f25967be361ddf8049f9e74d9283e6c6c79ca52bfc58cebd1603e794f4de28f3c5ade3d163ce049f8a4b631b3192ca1b680d9fc625dc670ed0970093f1e703ec366696330db52cd742505d68a1607afc9815fd2601bf85831de0127e79c86798f430b3ce0b69bd8d9eda616360b163d4450b76268584166c410314ffcec00af00049f84c763ce024fc1283c364a0f258000ab8ecd03080cd3b08ec160710182ced1,
n 51 8 [241,0,1,5,3,4,2] 0x93f618067be6d86049fb2049f9cc0257f16730095f9496012bf63258095f8127ebb16600fb0d86c3ccc960cf786c361ed2580257e28257ee86c3da28127e233d1fa1b26a8f43118127ec8033de1b067bda6033de0095fba095f8a0257e0d879a00a304093f644cec462676c8127e230067bc360cf792c0012bf140157003e2f1303341b0f042dffc0eb3c4c0c160533e049f8f3851ae03c79c093f64067bc00004afc00067bc1b0f7181f17a8dc60d879b47d1d2614602ff49814cf9177ef4750299f,
n 51 7 [0,1,5,3,4,134,129,2] 0x47923648f2461fef07b7c14deb791d725a6a7973535594a6b6f36e506014f3434fe00ef3450bed199a0b63923882cfba267df8a58d3a9a2ccdf685b1a91e6a55d545df80d6d544bfa9b58a3b4216f271067,
n 51 7 [81,0,1,5,3,4,134,2] 0x32479234e475c375790d7eaad2f36e50600ef3423bed49b73416c724712b445eff149f387c7d1ab685b1a91e6a034d4cdeadacb1da10b793883391e48f23d9f0ff787b7fa396ca6d0b42161ecf872df5,
n 51 8 [0,1,5,3,4,7,134,2] 0x5aec8988c4d95ae23026c899cc099fb8f67c0a6f4b61991c2675d2d9133f700a4ec673293899cc09ac3800c8e527004d9135db59001de009ab3a8da10d3f854616869fda32392d4666d258a4e635185a630b11a1e486230b650cad0c01302ffc519de3d13c1fc40a34b3d9f23df385a582cc71364fa263293c4d0b082cd8835644c4626cd4461303a814de09d44ea0ab92c26a92cc8e29398cc8f5318003fe09d42a82f2e2cb05d51,
n 51 7 [0,1,5,3,4,7,2,345] 0x23005791bfc187e00579dbe52cdd1e0aef25e40b9f0db19d9fc40be63c8165e2a5b1f984d0730668268ccd05b105a392ee0b441696f9c16885b4171031daa3ba9daa3b54766b54216e171067,
n 51 7 [82,0,1,5,3,4,129,2] 0x11e48f3a790e70d972e65e8ba6f36e506014f34249ed199a51878e48e2168a59b396262ed0b63523cd44d5154f8a4fd5d30237d89da10b7938833e48f24635df07b7fa396ca6d0b4235df07b7e203,
n 51 7 [82,0,1,5,4,7,2,16] 0xc8ac60057c5aabb1a5bcd2dcc75c36d04d73fb3413466d0b44164305a20b4b3e7682e3535aae600b7865feb1696aa803da10b70b8833ad763102f96b8165ee6293b42d085c42e203,
n 51 7 [82,0,1,5,3,7,2,14] 0xc86d2c00af9b0e74b637982a9e75d8c568ccd3aff6682682d0b4b7ce0b2182d105a216d05c52d5b3a9d728a7d4ebff59ba9ad5085b85c419d6ba582bbcb5c0b9f3ae323b42d085c42e203,
n 51 8 [82,0,1,5,3,4,7,2] 0xaf39947e5ce600af652d865873c47b0d2d903f763398fdcf0fe73636402c381fbb5765983ed46d08493c2a30b4249ed161c96a333692c3f731a8c2d318588d0f2431185b228c2ba2786f8858570b161d2cf66b8f7ce16960b31c4d95e898c7ef1342c20b3620d592ccdcbecd44628c4ea0a33f754965870fdd8cd62789eac6a9a05185505e5c5960baa2b5d92cd6fdecad711826166a4e4b01356735338499cdace0829bc1607ef880fde0b0537a20fb,
n 51 8 [210,0,1,5,3,4,2] 0x19cf6180c7f82675c19cf6419cf39804af84ce60095f532580257d8c9600136426bb1667b590063fc9063fc29c599ed240095f29812beab1667b4a60136426230673d90063fc9063fcb6031fe004afaac095f29804af8599e68028c10673d904cec133b0673c46012be09801fc18ff24063fc0095f31812be530095f000c7f0133b0415afc3767c04ced10673ce6136426730673d9018ff00000257ca604af98c0257c2ccf0409a8c10130197a2026568802750e07f,
n 51 7 [0,1,5,3,4,2,343] 0x7df285dd1d25bdfcd8e8fd3603bfa4dc1e490bcdadf3d3642e028bfa20b7b18e73cc65beff4335f00a2f42e8b3c4fc5f50bba4b63498c97d25a030780712e00e74ed09700a2f21703ec366691986da935d0b182eb4c6162a57a18013e000a2f1590c85c00003eee9e27cc617d219a161059a860818207f96058f658063e060be780517a171d9b8fcec0d0b80c9a8daa4818d80d56d7d35aac0faa9a061019b50aa0b03430182ea43,
n 51 8 [0,236,1,5,3,4,2] 0x145ec300f7fcdb0c0a2f640a2f3980337e2ce600cdfe92c019bec64b00cdf028bd763ac01f61b0d0f99920f7f86c343ed2400cdf31819bee8687da63028bc465686c95a188c0a2f6401eff241f7000337dd0337cc6019be008c9e561668343e08145e42e146b79f217028bd901eff00000337dd0337cc6019be0d0f80382327a8c01c1a1f342bc37a3880145ec9c0bcec466e6f3b640a2f11803dfe1b07bfc901eff00337dd0337d56019be0d0f9a00a3040cc3c2debc560b02b8f051ba3a8c032f02b8f,
n 51 8 [0,1,5,3,4,7,129,2] 0x16b88cad92b11ad76415b2567305686e35df029bd2d867a72b6182b437008eec67323b959cd8d92b5b7001e9c0056c95aedac8014f00ad59d46d08a17c2a30b450bed1e9c96a333692c47731a8c2d31c44656c9588e2c8ac2e2053785712b887dc7a72591de24b23b8ad13191dc001ef0ae2081b276463b640c467626760607ef0189819d80fde28cf0dea9e0fea0519cf3d5259e9c4776335a2cbf1381b1aa68184066d42aa4c0e20349d51,
n 51 7 [0,1,5,3,4,7,2,346] 0x19004f91bfc205e004f9db91a59ba3c347e4b2302e7c9633b3f843bcc6460597ba96c7e6134123db3413466682d0b21a2438a1a2434b3e763448616c6a035476035406a80cd606d030b79303067,
n 51 7 [81,0,1,5,4,7,2,16] 0x19758c009f8b0d7634b79a5b98eb92d04d73fb3413466d634603c5cc7c9f13647c62e2967ced0b62066b018ec06a80d50368185bc981833ad763087796b8165ee623bb42d082c0ea075]
def nb97 : Array Node := #[n 51 7 [81,0,1,5,3,7,2,14] 0x19252c009f9b5074b637982a9e75d8dd68ccd3aff6682682d8a5be744eb8033e18cf8cdb1a2c1ff685b10354063b01aa033581b40c2de4c0c19d6ba5868fcb5c0b9f3ae3d3b42d082c0ea075,
n 51 8 [81,0,1,5,3,4,7,2] 0x27ce6518037ce6009f652d865b73b67b0d2d90437633990dcf1de73636402db821bb5767583ed46d08477c2a30b423bed16dc96a333692c43731a8c2d31c4467596c7c471645195c40a34b3d95be7892c86eb6e898c86f1340a3040d93b231db2062314615d53bc7d40c8b80c975398faa4b2db886ec66b45bfe27036354d03080cda8554981c40693aa2b5c4675ae07c46b5d9002b0eb7a763567354b84a5cdace087d814de0305ffd40bff01829bd5,
n 51 8 [206,0,1,5,3,4,2] 0x2fbec300def15b0c17df6417df3980a178ace60142f292c0285ec64b0015b22b5d8affdac801bde5b037bda62bff696c0142f14142f0c715ffb4505f7c462b642b2ee0befb2006f792c0def2d8006f7857c5c142f14050bc0048bc0ad0c101588c56c82fbe230037bda606f796c037bc0142f14142f2980a17857fe68028c10de0f001590c17df398ad9159cc17df64037bc000050bc00037bc2bff0415a8c100ae21b73e5602ff540ac4d5053bf,
n 51 7 [0,1,5,3,4,2,521] 0xfb1b096fc002a3c36c39b734db0c6ce7d094fc002a3dd39c5e1a2ce7dc37496c6366325f436d0547b405478627f69227cd0547b4054781f61b0151ee1ff0db52cd740547ad03dd698c2c57104a7a22b0b17b782c85d0dcc8642e16e60b69bd8d9eda616360b0c78f510c70b740cbbe0b3405478184ea07df5426061f0f018f39db98ec79c0dcc0614f51b5429c0c6c06ab6be9ad5606e8318fc0668151ea82c0e20305d51,
n 51 8 [121,0,1,5,3,4,2] 0x311ec300dcfcc7618311ec8311e73008a7c873980453fa4b008a7b192c0453eb3b5762b3803ec362b38373e1b0aced745670453dd159c188f11f5a1b2799f43118311ec80373e1b06e7da60373e008a7ba08a7863808a7800917ab39a2b38311ecd99d88cdcfe76c8311e23006e7c360dcf85380dcf80229ee8229eab0114f000c7f567345670c02f0bb1f378f8182c1e6fc188f39851ae2bce60c47b22b380000229ee80ace51841e6fe8d4ba2146568851a675428c4d500c7f,
n 51 7 [0,161,1,5,4,7,2] 0x1d39c5e51673002bdec857bc022ff36407a78015ef642bdebb6e4d743160bad458051ff98cfaf03b5e602bdec8acbb85b215901c07dc028fde603ee499f342c20b34933e0815ef0007a7837bcaca0015ef00a3ff3319584732ef3632b6352ed2972b52ec6680165e06c9db98ed9037301aaebd555607d01bcea43cf55e6028fea68184066d42a82c649f0182c53bf82b3195817fe0663,
n 51 8 [0,1,5,4,7,2,16] 0x20e016b8002f80016bd1c596b9cc2d71598c000be96630005f02d73996b8045e16b800ae8da0d2f098c0b2fa30834bda6302d73996bd19103c1a5ed39d1b521c1a5e145d18521c1a5ed458000be4b0017c983e660d2f692cac2cc605978f2fe2059798cac2cec5e1605ae732d720f7a185ae5616561678ef8a2cae257151a2c0005f25800be56f9c0017c02972b0b340d2f044c0c4c0c0b2f318165e2789c566302d73996b8f385ae26062606787faa2c4ea27551a2c0005f21f7d4005f258002f80025f89819a06978217b1e0987e26060b0b8bf,
n 51 7 [151,0,1,5,3,7,2] 0xd8ebcd91a6c75c00b4f88c2d3e3ae11c4604bfc00b4f88c2d3e06ed23343619b0436d4d8046784706cc2d0470b11a19d72188c2ceb82da711b45a616360b04788febd10470119f1342c20b362080b4f88c2705c0c460996602ae0119e08e02ae4b5f340c2033496be086c7f03880c162e33c0b4f8004bfc12be269000b4f804678472589f99070474b134b4ced267134ce96d2589a581fbc2c07ef1303f7a582c00b9f,
n 51 8 [0,1,5,3,7,2,14] 0x19700b5c7770002d7a39b2d71d70b5c264b0eeec64b1ddc0b5d865ae3ae16b8004e8da0caf33258173f46660caf692c0b5c75cb5e8ca45e0caf68ebd1b531c195e14dd18531c195ed4d83bb98dddc909e10657b4c6132b0b02e7c9605cf95be70992c0b5c75cb5c85c2d72b0b2b0b3b67c5365712b8a8d360eee401f8bbb98c77700049f2b0b340caf044c0c9605cf8ecbea05cf92c4c0cec9e0605ae3ae5ae47ef3b0b5c4c0c4c0cf11f54d89d44eaa34d83bb98dddc4f138eee013389819a06578209c7e171de26060b0b8df,
n 51 8 [0,1,5,3,4,2,158] 0x76eb5f2076e03578016b9ccb5d8616b9db80e5e005aec32d73987778b25877763258eee76f46d003b709702d73996bd18f6bc151ed398000be4b0017d31c151ed2583bb98dddd21c151ed319db9585801dbf585816b9ccb5c85c2d700017c96002f95be70005f077745bbb98c77700049f2b0b340a8f04edc4c0c00edecc0c0b5ce65ae3ce16b8000be9b0017c96000be0eee6377713c4e3bb80025f89819a0547821721e171fe26060b0946f,
n 51 8 [0,1,5,3,4,7,2,158] 0x7d8002d7fb76e2d70ac05ae735aec34b3983bb82602d761ad739b1b0c0000be0eee518559c1f616b9cc1f6a3684151e15185a0a8f68002f92d4666d258eee635185a630b2b0b8f5a25710beb0590ba1b990c85c2dcc1656171006fa2571028d2cf656f9c2d2c1663898dfd1319dde268584166c41031303ad9aa27503b3018f39db98ec79c0dcc0626075f2ea89d40a339a7aa4b000be3bbb19ac4f1381b1aa68184066d42a82c0e20305d51,
n 51 8 [146,0,1,5,3,4,2] 0x2d764b5c2b9f36005aec96b83abe2c01d5f164b00757b192c03abc0b5d92d75d83cfdac802b9e4b0573d31c1e7ed25801d5e6303abd21c1e7ed31816bb25ae230b5c015cf2582b9e56f9c0573c00eaf4581d5e6300eaf00b94f2b0b340f3f040b5c465aec85ae00ae7a6c15cf2580ae7801d5e6303abc4f1380757805c9f89819a079f821725e1723e26060b046ff0edc02d7000003abd16016b81e7e0a8cd5182079f9b47d688ac162b4428ecd50980c26a8a3,
n 51 9 [0,1,5,3,4,7,2] 0x2d739d1ad8bd95b1f91efce65aec96bb0c0cb9e33d865aec80107633981073b4f9ccb5d900065c01072d75dd673c07b346742f5dd676b346d5b27b6b38425e8c248cf0d67684b80cb92c65cf9be6759da4b0107318839fa7c359da632d711a28fd0d93cffa188cb5d951ad97c2d6cdf11f07c56e1f12a0fc546a0af0b0197258cb9eabdf3832e020e6cff888398c10700a5d466ab3825aec9613cec465e4f3b64b5c46a35cc781ae5fea530faae5bea49afaa8d72be06032e779fa8cb92c197010731883a17bf13820e0133a8cd5670402ffc01fbcdfbe060b00a6f,
n 51 8 [645,0,1,5,3,4,2] 0x86f11810dec300021bc4604379cc02d1e525805a3d8c9602d1e0043788c086f0370b77b446185f86c2dde6649666dc2dded240168f14168f742dded140086f39810de230086f02b7b2401f7005a3dd05a3c50168f00b05f02b8820043788c086f1e70086f0c2fc913a86c4ea48617e1b005a3c50055c16ef348b81822606682dde086b5f83b5f898182c1c2fc0086f11810de3ce010de185f92c15acc96185f9202d1e00010de0b77b8c0ad33b8c05693076bf15a4c1c2fc03b7,
n 51 8 [646,0,1,5,3,4,2] 0x177ec8177e72e0005dfb205df9cc01ddea64b00eef0992c03bbc00bbf640bbf5d88cfdac84f7e1b119f9992130d88cfda4801dde5303bbd56233f694c00bbf640bbf017000992132d84f7e4801ddeab03bbca601dde016c1e05710400bbf398177ec805df84f7e4827504ea13df86c00eef4581dde5300eef013030404ea08217f8536f809d51002efd902efce60177e13dfa6c26484d3613df9201dde000177e119f8202746080980cbd10262b4410bfc03b7,
n 51 6 [0,1,5,3,201,642,2] 0xcb9e5cd391ce90df7235dd55f4a6f36e60c134149b7341685e45dcfb82cedde9334e0be98bb4161a8e7cd4069ab37abed5f5a16842d975]
def nb98 : Array Node := #[n 51 7 [0,1,5,3,201,2] 0xefec80efe1ce0003bfb203bf9cc027dfd25804fbc2392c5c3fd240077f64077f5d8fbb280e1b0eb330da0392009f7823827dee85c3e08e003bfb203bf873809f78051f83b77803ee009f7ba09f7823803bf80170f815be7040077f0e701dfd91f70e7407248bd436b56fa9245c0c36009f7ba09f7aac2e1f740407759a45ea0846e002b3e7,
n 51 7 [0,1,5,3,4,201,2] 0x3bfb2077f6180077f640efec30147e03efd39c5e51673ee5d01cbd8c6c5e632d7e93cfdd09f7f58c5c3e6309f78470147e00efec81dfd76dc9a09179989719803ded0970147eeb19f5998147e6ba16305d698c01dfd903bf90b85e4162147bd8013e00051f95bd807dcc6f7d3d98c2dd7b342c20b35ec10364edcc76c81b980c1c8fa8137d50177c0c1daf00a3f22ea9a07ea051f80d56d7d35aac0faa9a061019b50aa0b037b0182ea7b,
n 51 8 [0,161,1,5,3,4,2] 0xcbf640cbf61800197ec8197e73007a7f49600f4f3b1792c03d3c00cbf640cbf5d85ffdac8147e1b0eb330d85ffda4801e9e8b03d3dd0bffb5160065fb21597700cbf028fcb63ac01f7003d3dd0ad8b8065f8017b782b05ffc100cbf0000f4f028fcaccb815a837cadbf3e051f9201e9e000197e0bff9589702b52e56a5c17ff343b700032fce6065fb20197e051f925f7fa86cd05f5240a3f0d801e9ee81e9eab00f4f0101dd6682ffe082a6f802b0711f015ba38ac032f0711f,
n 51 7 [0,1,5,3,4,647,2] 0x4b5e2312d79cca49e234b61cd91a6d86962301f729ce2c8d16732918a0397b18c03cc65ae51e4f8a4b639b3192ca9b025af11896bc0dda466a8c225c15d768973531ccd2c6698ed4b3431c250431da2812d79cc4b5e230b730582fbef6061f3d8205e00a5bc9601f715ee2cf6285a2decd0b082cd7b040c05cec8c7602e06460309d40ebea84c0c5f1e0325d66d52581cd80ca6d653594c0caa9a061019b50aa0b037b0182ea7b,
n 51 8 [95,0,1,5,3,4,2] 0x2bfc46057f90b80015fe2302bfce600fcf292c01f9ec64b00fcf002bfc46057f81b82f7da230a5bc360bdf3324f8fe661b05efb49003f3c503f3c31c17bed1400aff39815fe2300aff02b3db79200fb801f9e8b03f3c500fcf00060f05605ef820057f88c0aff01700aff0a5bc930e7d436686fa9214b786c00fcf140fcf29807e7817be6979bc0c12d1f819a05ef8208d9e00ac151bc00aff11815fe7300aff0a5bc96056a63f25852de4807e7800057f817be0815d18205ef9a01db9580bfcd6056266b022cf,
n 51 8 [169,0,1,5,3,4,2] 0x42bd7608579cb800215ebb1bdc02a1fd2580a87a8c96002a1e37b8215ebb0deed0d86f7330d86f76ba37b82a1ee8dee00857aec10af037010af02b7b2401f700543dd0543c31c0543c1bdc66dee68dee0085781b8215ebb010af05186d464895de1b00543dd0543d5602a1e0dee336f7346f70b5ef0015a200857aec06f712bbc960ad464b12bbc91bdc00042bc3b7015a22b058ad10060f2b4ce6b02b13359f74ce03,
n 51 8 [140,0,1,5,3,4,2] 0x3579cc06af618000d5ec301abce600d3f8b069f8413c01a7ec60d3f6300d3f001abce60357d19d4fc4b7ed398000be4800be1b12dfb490034fcc6069fa43896fda63001abce6035790b803578000be4800be5b0005f0034fd16069f98c034fc0149bc0ae20800d5e7301abc79c01abc0005f0d800be48002f801a7e63034fc4f138069f80025f89819a12df8216b9e16bbe26060b0cc8f001abd8603579cc01abc3b7000d3f00006af096fc1056a30405688ac162b44560b2bb31d84c06131d82b,
n 51 9 [0,1,5,3,4,2,16] 0x838ad521e9002fa58cb9db91efd2c00be919700f73987b9cb80001ee0041e2c96041ced3e4b041c56a11f6ef7084b9db9263c3bdda12e01ee730f7345f9d0ff7bb4e6002f86f7b99927cef330def7692020e8b107487deed459585b78fc2cedc93ff13b729b7c4ac2d65be1601ee730f73d07a181ee002f96cd67ef6495bd96c005f24041d1620e696f8820e014b95859adee08ad795e0676e506f6b3b72227b58ad473e0601ee730f71e703dc005f24ef9f50d9adbea4800be1b0107458839677dac1076f734cdde0609933c0cd6f7040b0fc0befc560b01dff,
n 51 6 [0,1,5,176,588,4,2] 0x1e635c7386be18d7c3f31bf31b2918d7296fccaeb46bed9a336999a3328c3c46b91a3e7a7105962c5da16c42bbf1ae06068ff981957018797c0ca28ed030b79303067,
n 51 7 [0,1,5,176,4,2] 0x1f3c35c07cf618000f9e2301f3c35c55c4600bf786c17ef798597e1b001f3c35c07cf0371570d7005fbde60bf786c2cbf79d9b5d0b30ba2cc007cf0d701f3c462ae1ae00bf7bcc17ef698597ef30033c50af175905f1142b85ba0b305666857882003e788c07cf0d70005fbc360bf7bcc01f3c0233c0797c0157002cbf013c4e08004e02789d1,
n 51 7 [0,1,5,3,176,4,2] 0x6d8736469b618007cf1181f3ce6825f118f5bc9606af0dad7258d67c3600f9e2303e79cc04678b2fc960233c2fde4b0119e157000f9e2303e781bb48cd0d99a58cc36d4b340c7f08970401ff684b808cf59836610119e162343732188c2dcc16d37b1b3db4c2c6c160d6fc408de880c5e160d378046785744d07f10119f1342c20b3620803e788c0f9e3ce06460325b58d9ac9606360312cfdac00af000233c4dac055dacd03080cd6b09ac160710182dad1,
n 51 8 [151,0,1,5,3,4,2] 0x33fc46067fb0c000cff11819fe7300cff004bfc36097f9d93c238233ca1b0033fc46067f81b86d7da23004bfd36097f86c36bed4d8119ee85985d0dafb450033fce6067f88c033fc012ff0d825fed3012ff0233c5365fc5d3427c450233dd05982b3341b5f0400cff1182705c0012ff0d826cdc033fc08cf298b30055c007c3c09836be085adf82a078130770f00cff000012ff0000cff0233c4c83809b7dbc4d4e9e04678a0daf898970134ce2699c04fa389f47013017f8980bfc1dc3c04f7,
n 51 7 [0,1,5,3,675,4,2] 0x12c39bca6d86009afd9135f9cc9e5ec8bebc9606af256b92c6cde4b19ce2f28b39b1b3164b63498c97164855c0135fb226bf5db72685399a46614ed49aa3089704006f68973521c2c60a43b4c61602e8792180b85e4165b7b49ecb6169058ae2074f445616329f0598e316898c2d171342c20b36208135f9cc4d7ec81b980c96b9b35920736030673dac099e6b030fc0109f98c055dacd03080cd6b09ac160710182dad1,
n 51 8 [96,0,1,5,3,4,2] 0x183ec8183ec3000307d90307c79c0307c0112f24112f25884fca480183ec8183ebb05c7b590044bc9044bc29c171ed24213f74171e114b6de174171ed1400c1f640c1f01700c1f0044bc9044bcb60225e109f8a6ccf8ba685f88a109fba05c79a650f0b04e25e1668171e080183ec30307d900c1f0044bd360897920225e0268d9f1401570006cf02605c78203abe07d5e04c13efc0307c000044bc000307c213f31809b7d3cc6109f8a05c78cc04e8c66026032f3d809959ec0757c04f7,
n 51 8 [0,546,1,5,3,4,2] 0x24bd9024bd86000497b204979cc024bc0173f24173f258b53ca480125ec8125ebb099fb59005cfc905cfc36133f69216a7ba133f08a75987099fb450024bd9024bc85c00173f24007dc52b8ba571142d4f74133f342b8582561668267e08049780000b9f800049785a9e63026eb3185a9e28267e00e026a5c01c133f344f700024bce60497b20125e00b9f86c173f2405cfc04dac50055c0340bc04ea083b8f85ad7809d510771f04f2c13cb0ab1f,
n 51 8 [471,0,1,5,3,4,2] 0x2cfc46059fb0c000b3f118167e72e0167e007ef96c0fdf2b08e26af296c00b3f118167e06e1c4f688c00fdf2d81fbed30e27b4b61357ba1c4f08a2b74389ed1400b3f618167e2300b3f003f7d3607ef96c03f7c26af142b8857109abdd02b0b040ae2080167e2302cfc05c02cfc00fdf6981fbe5b00fdf0136b14015700b58f013a8216b3e0a17e02754402cfc00003f7c0002cfc26af4581315a2c26af141c4f19809d18cc1c4f344f7009aa130184d5050bf]
def nb99 : Array Node := #[n 51 8 [195,0,1,5,3,4,2] 0xe0f5d8dce000707aec0e0f39700e0f0089bc3651b18f37ca1bdced5d8dce0707aec373b436373844de1b0dced7437385d1b9c00e0f5d81c1e06e01c1e0113786c226f698028dd518a1e6fba0dce0b739a373801c1e06e0707aec0383c0226f0d844de14e044de026d62802ae0dce0b739a37385aff85abf809d5100383d76003738000707879be63026a331879be289ee026a5cf6026567b009aa130184d5006cf,
n 51 8 [144,0,1,5,3,4,2] 0x72f3980e5ec30001cbd8603979cc001cbc77705b3c963bb800e5e7301cbe8ce6be253f69cc016cf2582d9e98e253f692c1ddc5777744a7ed140072f3980e5e42e00e5e00b6792c16cf2b7ce02d9e0eeeebbb8a3bb80024f95859a129f82003979cc072f1e70072f005b3d360b6792c05b3c1ddc5777298eee0092fe0275042687c268fc04ea8800e5e73001ddc0001cbc3b70094fc6604d4633013eb218131590c026a84c0613542603,
n 51 9 [0,1,5,3,4,2,14] 0x19700003dc019709addbcbddd8c41d3dc8f7ec7ddca20e01eec30f739703dc065d3632e78cf63eee54d84d6efeddce6612e9ee4adf33dced09700f76187b9dfbce8bfb9dac301974d8cba63ee76a6ddddddce114fd5e17773b4509aa0fc2d3dc865ef69ee42af7b09a71fc2c03dd861ee42e07b80cba6c65cb93ef60cbbbb8a6d0f8ba6bbf88aeeeeb739a69bf0b04e2fe166b738226069e2f034f7221fd53dc945f5130362ef81807bb0c3dce4de7607b80cba6c65cd6ff5065dddca6880f6b144daca6eee2804ce26066b73820605e03f3e26060b0196f,
n 51 10 [0,1,5,3,4,2] 0xf7619979b651cdf36c30f7643dce641e2d9494fc59cc3dd9197259076325755ec64b20e5243dd7625d6d1ecada7d6d5ebb12ed6465c3625ccc95b5f9986c4bb49107744b8455b6785d12ed143dc46ad2f43656c3e86230f76465cb6c1cf7b256dbef65b1972441c55b77c5d60dfc451077425cd5b7f8582be5f0b3425c10f7656cfe76235b8f9db21ee2319725215f50dadcbea48cb86c41ca6b73f6b156e9ed6531071425cd56ff8182b75f033425c10032f002ff4db78182c747]
def nodesGet (i : Nat) : Option Node :=
 (if i<800 then (if i<400 then (if i<192 then (if i<96 then (if i<48 then (if i<16 then nb0[i]? else (if i<32 then nb1[i-16]? else nb2[i-32]?)) else (if i<64 then nb3[i-48]? else (if i<80 then nb4[i-64]? else nb5[i-80]?))) else (if i<144 then (if i<112 then nb6[i-96]? else (if i<128 then nb7[i-112]? else nb8[i-128]?)) else (if i<160 then nb9[i-144]? else (if i<176 then nb10[i-160]? else nb11[i-176]?)))) else (if i<288 then (if i<240 then (if i<208 then nb12[i-192]? else (if i<224 then nb13[i-208]? else nb14[i-224]?)) else (if i<256 then nb15[i-240]? else (if i<272 then nb16[i-256]? else nb17[i-272]?))) else (if i<336 then (if i<304 then nb18[i-288]? else (if i<320 then nb19[i-304]? else nb20[i-320]?)) else (if i<368 then (if i<352 then nb21[i-336]? else nb22[i-352]?) else (if i<384 then nb23[i-368]? else nb24[i-384]?))))) else (if i<592 then (if i<496 then (if i<448 then (if i<416 then nb25[i-400]? else (if i<432 then nb26[i-416]? else nb27[i-432]?)) else (if i<464 then nb28[i-448]? else (if i<480 then nb29[i-464]? else nb30[i-480]?))) else (if i<544 then (if i<512 then nb31[i-496]? else (if i<528 then nb32[i-512]? else nb33[i-528]?)) else (if i<560 then nb34[i-544]? else (if i<576 then nb35[i-560]? else nb36[i-576]?)))) else (if i<688 then (if i<640 then (if i<608 then nb37[i-592]? else (if i<624 then nb38[i-608]? else nb39[i-624]?)) else (if i<656 then nb40[i-640]? else (if i<672 then nb41[i-656]? else nb42[i-672]?))) else (if i<736 then (if i<704 then nb43[i-688]? else (if i<720 then nb44[i-704]? else nb45[i-720]?)) else (if i<768 then (if i<752 then nb46[i-736]? else nb47[i-752]?) else (if i<784 then nb48[i-768]? else nb49[i-784]?)))))) else (if i<1200 then (if i<992 then (if i<896 then (if i<848 then (if i<816 then nb50[i-800]? else (if i<832 then nb51[i-816]? else nb52[i-832]?)) else (if i<864 then nb53[i-848]? else (if i<880 then nb54[i-864]? else nb55[i-880]?))) else (if i<944 then (if i<912 then nb56[i-896]? else (if i<928 then nb57[i-912]? else nb58[i-928]?)) else (if i<960 then nb59[i-944]? else (if i<976 then nb60[i-960]? else nb61[i-976]?)))) else (if i<1088 then (if i<1040 then (if i<1008 then nb62[i-992]? else (if i<1024 then nb63[i-1008]? else nb64[i-1024]?)) else (if i<1056 then nb65[i-1040]? else (if i<1072 then nb66[i-1056]? else nb67[i-1072]?))) else (if i<1136 then (if i<1104 then nb68[i-1088]? else (if i<1120 then nb69[i-1104]? else nb70[i-1120]?)) else (if i<1168 then (if i<1152 then nb71[i-1136]? else nb72[i-1152]?) else (if i<1184 then nb73[i-1168]? else nb74[i-1184]?))))) else (if i<1392 then (if i<1296 then (if i<1248 then (if i<1216 then nb75[i-1200]? else (if i<1232 then nb76[i-1216]? else nb77[i-1232]?)) else (if i<1264 then nb78[i-1248]? else (if i<1280 then nb79[i-1264]? else nb80[i-1280]?))) else (if i<1344 then (if i<1312 then nb81[i-1296]? else (if i<1328 then nb82[i-1312]? else nb83[i-1328]?)) else (if i<1360 then nb84[i-1344]? else (if i<1376 then nb85[i-1360]? else nb86[i-1376]?)))) else (if i<1488 then (if i<1440 then (if i<1408 then nb87[i-1392]? else (if i<1424 then nb88[i-1408]? else nb89[i-1424]?)) else (if i<1456 then nb90[i-1440]? else (if i<1472 then nb91[i-1456]? else nb92[i-1472]?))) else (if i<1536 then (if i<1504 then nb93[i-1488]? else (if i<1520 then nb94[i-1504]? else nb95[i-1520]?)) else (if i<1568 then (if i<1552 then nb96[i-1536]? else nb97[i-1552]?) else (if i<1584 then nb98[i-1568]? else nb99[i-1584]?)))))))
def viewCount : Nat := 52
def nodeCount : Nat := 1588
def rootViewId : Nat := 51

def fastViews : Fast.Table View := ⟨viewCount,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨nodeCount,nodesGet⟩
abbrev ck := Fast.checkNodeAt labelAt fastViews fastNodes
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt labelAt fastViews fastNodes) 0 52 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn0 : Fast.passBlock ck 0 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn32 : Fast.passBlock ck 32 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn64 : Fast.passBlock ck 64 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn96 : Fast.passBlock ck 96 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn128 : Fast.passBlock ck 128 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn160 : Fast.passBlock ck 160 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn192 : Fast.passBlock ck 192 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn224 : Fast.passBlock ck 224 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn256 : Fast.passBlock ck 256 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn288 : Fast.passBlock ck 288 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn320 : Fast.passBlock ck 320 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn352 : Fast.passBlock ck 352 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn384 : Fast.passBlock ck 384 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn416 : Fast.passBlock ck 416 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn448 : Fast.passBlock ck 448 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn480 : Fast.passBlock ck 480 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn512 : Fast.passBlock ck 512 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn544 : Fast.passBlock ck 544 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn576 : Fast.passBlock ck 576 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn608 : Fast.passBlock ck 608 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn640 : Fast.passBlock ck 640 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn672 : Fast.passBlock ck 672 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn704 : Fast.passBlock ck 704 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn736 : Fast.passBlock ck 736 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn768 : Fast.passBlock ck 768 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn800 : Fast.passBlock ck 800 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn832 : Fast.passBlock ck 832 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn864 : Fast.passBlock ck 864 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn896 : Fast.passBlock ck 896 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn928 : Fast.passBlock ck 928 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn960 : Fast.passBlock ck 960 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn992 : Fast.passBlock ck 992 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1024 : Fast.passBlock ck 1024 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1056 : Fast.passBlock ck 1056 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1088 : Fast.passBlock ck 1088 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1120 : Fast.passBlock ck 1120 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1152 : Fast.passBlock ck 1152 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1184 : Fast.passBlock ck 1184 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1216 : Fast.passBlock ck 1216 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1248 : Fast.passBlock ck 1248 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1280 : Fast.passBlock ck 1280 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1312 : Fast.passBlock ck 1312 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1344 : Fast.passBlock ck 1344 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1376 : Fast.passBlock ck 1376 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1408 : Fast.passBlock ck 1408 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1440 : Fast.passBlock ck 1440 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1472 : Fast.passBlock ck 1472 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1504 : Fast.passBlock ck 1504 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1536 : Fast.passBlock ck 1536 32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1568 : Fast.passBlock ck 1568 20 = true := by decide +kernel
theorem mn1 : Fast.PassRange ck 0 64 := Fast.rm (Fast.rb cn0) (Fast.rb cn32)
theorem mn2 : Fast.PassRange ck 0 96 := Fast.rm mn1 (Fast.rb cn64)
theorem mn3 : Fast.PassRange ck 0 128 := Fast.rm mn2 (Fast.rb cn96)
theorem mn4 : Fast.PassRange ck 0 160 := Fast.rm mn3 (Fast.rb cn128)
theorem mn5 : Fast.PassRange ck 0 192 := Fast.rm mn4 (Fast.rb cn160)
theorem mn6 : Fast.PassRange ck 0 224 := Fast.rm mn5 (Fast.rb cn192)
theorem mn7 : Fast.PassRange ck 0 256 := Fast.rm mn6 (Fast.rb cn224)
theorem mn8 : Fast.PassRange ck 0 288 := Fast.rm mn7 (Fast.rb cn256)
theorem mn9 : Fast.PassRange ck 0 320 := Fast.rm mn8 (Fast.rb cn288)
theorem mn10 : Fast.PassRange ck 0 352 := Fast.rm mn9 (Fast.rb cn320)
theorem mn11 : Fast.PassRange ck 0 384 := Fast.rm mn10 (Fast.rb cn352)
theorem mn12 : Fast.PassRange ck 0 416 := Fast.rm mn11 (Fast.rb cn384)
theorem mn13 : Fast.PassRange ck 0 448 := Fast.rm mn12 (Fast.rb cn416)
theorem mn14 : Fast.PassRange ck 0 480 := Fast.rm mn13 (Fast.rb cn448)
theorem mn15 : Fast.PassRange ck 0 512 := Fast.rm mn14 (Fast.rb cn480)
theorem mn16 : Fast.PassRange ck 0 544 := Fast.rm mn15 (Fast.rb cn512)
theorem mn17 : Fast.PassRange ck 0 576 := Fast.rm mn16 (Fast.rb cn544)
theorem mn18 : Fast.PassRange ck 0 608 := Fast.rm mn17 (Fast.rb cn576)
theorem mn19 : Fast.PassRange ck 0 640 := Fast.rm mn18 (Fast.rb cn608)
theorem mn20 : Fast.PassRange ck 0 672 := Fast.rm mn19 (Fast.rb cn640)
theorem mn21 : Fast.PassRange ck 0 704 := Fast.rm mn20 (Fast.rb cn672)
theorem mn22 : Fast.PassRange ck 0 736 := Fast.rm mn21 (Fast.rb cn704)
theorem mn23 : Fast.PassRange ck 0 768 := Fast.rm mn22 (Fast.rb cn736)
theorem mn24 : Fast.PassRange ck 0 800 := Fast.rm mn23 (Fast.rb cn768)
theorem mn25 : Fast.PassRange ck 0 832 := Fast.rm mn24 (Fast.rb cn800)
theorem mn26 : Fast.PassRange ck 0 864 := Fast.rm mn25 (Fast.rb cn832)
theorem mn27 : Fast.PassRange ck 0 896 := Fast.rm mn26 (Fast.rb cn864)
theorem mn28 : Fast.PassRange ck 0 928 := Fast.rm mn27 (Fast.rb cn896)
theorem mn29 : Fast.PassRange ck 0 960 := Fast.rm mn28 (Fast.rb cn928)
theorem mn30 : Fast.PassRange ck 0 992 := Fast.rm mn29 (Fast.rb cn960)
theorem mn31 : Fast.PassRange ck 0 1024 := Fast.rm mn30 (Fast.rb cn992)
theorem mn32 : Fast.PassRange ck 0 1056 := Fast.rm mn31 (Fast.rb cn1024)
theorem mn33 : Fast.PassRange ck 0 1088 := Fast.rm mn32 (Fast.rb cn1056)
theorem mn34 : Fast.PassRange ck 0 1120 := Fast.rm mn33 (Fast.rb cn1088)
theorem mn35 : Fast.PassRange ck 0 1152 := Fast.rm mn34 (Fast.rb cn1120)
theorem mn36 : Fast.PassRange ck 0 1184 := Fast.rm mn35 (Fast.rb cn1152)
theorem mn37 : Fast.PassRange ck 0 1216 := Fast.rm mn36 (Fast.rb cn1184)
theorem mn38 : Fast.PassRange ck 0 1248 := Fast.rm mn37 (Fast.rb cn1216)
theorem mn39 : Fast.PassRange ck 0 1280 := Fast.rm mn38 (Fast.rb cn1248)
theorem mn40 : Fast.PassRange ck 0 1312 := Fast.rm mn39 (Fast.rb cn1280)
theorem mn41 : Fast.PassRange ck 0 1344 := Fast.rm mn40 (Fast.rb cn1312)
theorem mn42 : Fast.PassRange ck 0 1376 := Fast.rm mn41 (Fast.rb cn1344)
theorem mn43 : Fast.PassRange ck 0 1408 := Fast.rm mn42 (Fast.rb cn1376)
theorem mn44 : Fast.PassRange ck 0 1440 := Fast.rm mn43 (Fast.rb cn1408)
theorem mn45 : Fast.PassRange ck 0 1472 := Fast.rm mn44 (Fast.rb cn1440)
theorem mn46 : Fast.PassRange ck 0 1504 := Fast.rm mn45 (Fast.rb cn1472)
theorem mn47 : Fast.PassRange ck 0 1536 := Fast.rm mn46 (Fast.rb cn1504)
theorem mn48 : Fast.PassRange ck 0 1568 := Fast.rm mn47 (Fast.rb cn1536)
theorem mn49 : Fast.PassRange ck 0 1588 := Fast.rm mn48 (Fast.rb cn1568)
theorem certifiedNodes : Fast.PassRange ck 0 1588 := mn49

end SignedProjection

abbrev W64 := BitVec 64

def pt64 (m : ℕ) : X := fun i : Fin 7 => if i.val = 0 then false else m.testBit (i.val - 1)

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

theorem norm64_eq_zero_iff (u : W64) (hu : norm64 u = 0) : u = 0 ∨ u = BitVec.allOnes 64 := by
  unfold norm64 at hu
  cases h : u[0]
  · simp [h] at hu; exact Or.inl hu
  · simp [h] at hu
    have := congrArg (~~~ ·) hu
    simpa using Or.inr this

theorem holds64_comb_zero (S : Finset W64) (t : Bool) (a b : F)
    (ha : Holds64 S (proj64 a)) (hb : Holds64 S (proj64 b))
    (hz : norm64 (proj64 a) = 0 ∨ norm64 (proj64 b) = 0) :
    Holds64 S (proj64 (comb t a b)) := by
  have hc : proj64 (comb t a b) = if t then proj64 a &&& proj64 b else proj64 a ||| proj64 b := by
    cases t
    · exact proj64_or a b
    · exact proj64_and a b
  rw [hc]
  rcases hz with hx0 | hy0
  · rcases norm64_eq_zero_iff _ hx0 with h | h <;> rw [h] <;> cases t
    · simp only [Bool.false_eq_true, ite_false]
      rw [show (0 : W64) ||| proj64 b = proj64 b from BitVec.zero_or]; exact hb
    · left; simp only [ite_true]
      rw [show (0 : W64) &&& proj64 b = 0 from BitVec.zero_and]; exact norm64_zero
    · left; simp only [Bool.false_eq_true, ite_false]
      rw [BitVec.allOnes_or]; exact norm64_allOnes
    · simp only [ite_true]
      rw [BitVec.allOnes_and]; exact hb
  · rcases norm64_eq_zero_iff _ hy0 with h | h <;> rw [h] <;> cases t
    · simp only [Bool.false_eq_true, ite_false]
      rw [show proj64 a ||| (0 : W64) = proj64 a from BitVec.or_zero]; exact ha
    · left; simp only [ite_true]
      rw [show proj64 a &&& (0 : W64) = 0 from BitVec.and_zero]; exact norm64_zero
    · left; simp only [Bool.false_eq_true, ite_false]
      rw [BitVec.or_allOnes]; exact norm64_allOnes
    · simp only [ite_true]
      rw [BitVec.and_allOnes]; exact ha

theorem holds64_comb (S : Finset W64) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds64 S (proj64 a)) (hb : Holds64 S (proj64 b)) :
    Holds64 S (proj64 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds64 (insert z S) (proj64 (comb t a b)) := by
  rcases ha with hx0 | hxm
  · exact Or.inl (holds64_comb_zero S t a b (Or.inl hx0) hb (Or.inl hx0))
  rcases hb with hy0 | hym
  · exact Or.inl (holds64_comb_zero S t a b (Or.inr hxm) (Or.inl hy0) (Or.inr hy0))
  have hc : proj64 (comb t a b) = if t then proj64 a &&& proj64 b else proj64 a ||| proj64 b := by
    cases t
    · exact proj64_or a b
    · exact proj64_and a b
  rw [hc]
  generalize hx_def : proj64 a = x at hxm ⊢
  generalize hy_def : proj64 b = y at hym ⊢
  have ex : x = norm64 x ∨ x = ~~~(norm64 x) := by unfold norm64; cases h : x[0] <;> simp
  have ey : y = norm64 y ∨ y = ~~~(norm64 y) := by unfold norm64; cases h : y[0] <;> simp
  generalize hu_eq : norm64 x = u at hxm ex
  generalize hv_eq : norm64 y = v at hym ey
  have hu0 : u[0] = false := hS0 u hxm
  have hv0 : v[0] = false := hS0 v hym
  by_cases huv : u = v
  · left
    subst huv
    rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
      simp only [Holds64, Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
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
        ∃ z ∈ SignedProjection.signedOps u v, Holds64 (insert z S) (if t then x &&& y else x ||| y) :=
      ⟨z, hz, Or.inr (by simp [heq])⟩
    rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
    · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
        rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
        rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm64_not]
        exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
    · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
        rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
        rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by rw [BitVec.not_and, BitVec.not_not], norm64_not]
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

def indep0 (g : F) : Prop :=
  ∀ x y : X, (∀ i : Fin 7, i ≠ 0 → x i = y i) → g x = g y

theorem indep0_or_zero_of_av {s : Set F} (hs : ∀ g ∈ s, indep0 g ∨ norm64 (proj64 g) = 0)
    {f : F} (hf : Av s f) : indep0 f ∨ norm64 (proj64 f) = 0 := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (fun _ _ _ => rfl)
  · rcases hs u hu with hi | hz
    · left
      rcases heq with rfl | rfl
      · exact hi
      · intro x y hxy; exact congrArg (! ·) (hi x y hxy)
    · right
      rcases heq with rfl | rfl
      · exact hz
      · rw [proj64_not, norm64_not]; exact hz

theorem indep0_comb (tag : Bool) {a b : F} (ha : indep0 a) (hb : indep0 b) :
    indep0 (comb tag a b) := by
  intro x y hxy
  cases tag <;> simp [comb, ha x y hxy, hb x y hxy]

theorem prog_to_build64_drop1 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W64, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds64 S (proj64 g)) →
      (∀ g ∈ s, indep0 g ∨ norm64 (proj64 g) = 0) →
      ¬ indep0 f → norm64 (proj64 f) ≠ 0 →
      1 ≤ k ∧ CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f)) (k - 1) S := by
  induction p with
  | @done s f h =>
    intro S _ _ hs hni hnz
    rcases indep0_or_zero_of_av hs h with hi | hz
    · exact (hni hi).elim
    · exact (hnz hz).elim
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hs hni hnz
    refine ⟨Nat.succ_le_succ (Nat.zero_le k), ?_⟩
    change CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f)) k S
    have hha := holds64_of_av hS ha
    have hhb := holds64_of_av hS hb
    rcases indep0_or_zero_of_av hs ha with hia | hza
    · rcases indep0_or_zero_of_av hs hb with hib | hzb
      · have hs' : ∀ g ∈ insert (comb tag a b) s, indep0 g ∨ norm64 (proj64 g) = 0 := by
          intro g hg
          rcases Set.mem_insert_iff.mp hg with rfl | hg
          · exact Or.inl (indep0_comb tag hia hib)
          · exact hs g hg
        rcases holds64_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
        · have ⟨hk1, hb'⟩ := ih S hS0 (fun g hg => by
            rcases Set.mem_insert_iff.mp hg with rfl | hg
            · exact h0
            · exact hS g hg) hs' hni hnz
          exact SignedProjection.pad_build (Nat.sub_le k 1) hb'
        · have ⟨hk1, hb'⟩ := ih (insert z S) (fun w hw => by
            rcases Finset.mem_insert.mp hw with h | hw
            · rw [h]; exact signedOps64_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
            · exact hS0 w hw) (fun g hg => by
            rcases Set.mem_insert_iff.mp hg with rfl | hg
            · exact h1
            · rcases hS g hg with h0' | hm'
              · exact Or.inl h0'
              · exact Or.inr (Finset.mem_insert_of_mem hm')) hs' hni hnz
          cases k with
          | zero => omega
          | succ k' => exact Or.inr ⟨u, hu, v, hv, hne, z, hz, hb'⟩
      · have h0 := holds64_comb_zero S tag a b hha hhb (Or.inr hzb)
        exact prog_to_build64 tail S hS0 (fun g hg => by
          rcases Set.mem_insert_iff.mp hg with rfl | hg
          · exact h0
          · exact hS g hg) hnz
    · have h0 := holds64_comb_zero S tag a b hha hhb (Or.inl hza)
      exact prog_to_build64 tail S hS0 (fun g hg => by
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h0
        · exact hS g hg) hnz

def vars64 : List W64 :=
  [0xaaaaaaaaaaaaaaaa#64,
   0xcccccccccccccccc#64,
   0xf0f0f0f0f0f0f0f0#64,
   0xff00ff00ff00ff00#64,
   0xffff0000ffff0000#64,
   0xffffffff00000000#64]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem target_norm : norm64 (proj64 target) = 0xffffffeefefafc80#64 := by decide +kernel

theorem target_not_indep0 : ¬ indep0 target := by
  intro hi
  have h := hi (fun i : Fin 7 => (12 : Nat).testBit i.val)
               (fun i : Fin 7 => (13 : Nat).testBit i.val)
               (by decide)
  have hne : target (fun i : Fin 7 => (12 : Nat).testBit i.val) ≠
             target (fun i : Fin 7 => (13 : Nat).testBit i.val) := by decide +kernel
  exact hne h

def rootMatches64 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xffffffeefefafc80#64 : W64) &&
      SignedProjection.vk v == 10 &&
      (SignedProjection.vs v).toFinset == vars64.toFinset

theorem no_target_10 : ¬ CoreSigned.build SignedProjection.signedOps (0xffffffeefefafc80#64 : W64) 10 vars64.toFinset := by
  have shape : rootMatches64 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewId) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewId with
  | none => simp [rootMatches64, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.labelAt SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches64, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low12_target : Low 12 target := by
  intro k p
  by_contra hlt
  have ⟨_, hb⟩ := prog_to_build64_drop1 p vars64.toFinset
    (fun u hu => by
      simp only [vars64, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel))
    (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inl (fun x y hxy => hxy 1 (by decide))
      · exact Or.inl (fun x y hxy => hxy 2 (by decide))
      · exact Or.inl (fun x y hxy => hxy 3 (by decide))
      · exact Or.inl (fun x y hxy => hxy 4 (by decide))
      · exact Or.inl (fun x y hxy => hxy 5 (by decide))
      · exact Or.inl (fun x y hxy => hxy 6 (by decide)))
    target_not_indep0
    (by rw [target_norm]; decide)
  rw [target_norm] at hb
  have hk : k - 1 ≤ 10 := by omega
  exact no_target_10 (SignedProjection.pad_build hk hb)

theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 12 ≤ t := by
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
  have hlow := low12_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_112108__k12_aux

theorem PEqualNP.Outside.V_meta_112108__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934081957729460224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938449240934081957729460224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_112108__k12_aux.upper, PEqualNP.Outside.V_meta_112108__k12_aux.lower⟩
