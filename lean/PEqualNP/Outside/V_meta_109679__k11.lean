import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_109679__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (340282362875505157600956364164895342592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩], 17⟩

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
def wb0 : Array (BitVec 128) := #[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xffffffffffffffff0000000000000000,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffffffff00000000ffffffff00000000,0xffff0000ffff0000ffff0000ffff0000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xf0f00000f0f00000f0f00000f0f00000,0xa000a000a000a000a000a000a000a000,0xffffffff000000000000000000000000,0x50500000505000005050000050500000,0x50005000500050005000500050005000,0xa00a0000a00a0000a00a0000a00a0000,0xa00aa00aa00aa00a0000000000000000,0x50505050000000005050505000000000,0x50505050505050500000000000000000,0xa00aa00a00000000a00aa00a00000000,0x44224422442244220000000000000000,0x44224422000000004422442200000000,0x22222222000000002222222200000000,0x44441111000000004444111100000000,0x44441111444411110000000000000000,0x22222222222222220000000000000000,0xffff000000000000ffff000000000000,0x44220000442200004422000044220000,0x44004400440044004400440044004400,0x80088008800880088008800880088008,0x44440000444400004444000044440000,0x22220000222200002222000022220000,0x22002200220022002200220022002200,0x40404040404040404040404040404040,0x44001100440011004400110044001100]
def wb1 : Array (BitVec 128) := #[0xffff0000ffff00000000000000000000,0x40204020402040204020402040204020,0x40401010404010104040101040401010,0x20202020202020202020202020202020,0xa0a0a0a0a0a0a0a00000000000000000,0xa0a00000a0a00000a0a00000a0a00000,0xf0f0f0f0f0f0f0f0f0f0f0f0,0xffff0000000000000000000000000000,0xf0f00000f0f000000000000000000000,0xff000000ff000000ff000000ff0000,0xa0a0a0a000000000a0a0a0a000000000,0x88880000888800008888000088880000,0xcccc0000cccc00000000000000000000,0x41414141000000000000000000000000,0x40404040404040400000000000000000,0xa00aa00a000000000000000000000000,0x22222222000000000000000000000000,0x80808080000000008080808000000000,0x82828282000000000000000000000000,0x44441111000000000000000000000000,0x82008200000000008200820000000000,0x50505050000000000000000000000000,0x82820000000000008282000000000000,0x44224422000000000000000000000000,0x40004000400040004000400040004000,0x41004100410041000000000000000000,0x20002000200020002000200020002000,0x41410000414100000000000000000000,0xf0f00000f0f00000f0f00000,0x80808080808080808080808080808080,0xffccffccffccffcc0000000000000000,0x40400000404000004040000040400000]
def wb2 : Array (BitVec 128) := #[0x40001000400010004000100040001000,0x20200000202000002020000020200000,0x40200000402000004020000040200000,0xffffffffffff0000000000000000,0xffff0000ffff0000ffff0000,0xffff00000000ffffffff00000000,0x40000000400000004000000040000000,0xff00ff00ff00ff000000000000000000,0x10101010000000000000000000000000,0xffffff00ff00ff00ff00ff00ff00ff00,0xffff00000f0f00000f0f00000f0f0000,0x40400000404000000000000000000000,0x40004000400040000000000000000000,0xffffffff0000000000000000,0xf0f0000f0f000000000000000000000,0x33330000cccc00000000000000000000,0xcc000000cc000000cc000000cc000000,0x33cc00000000000033cc000000000000,0xf0f0f0f000000000000000000000000,0x22880000228800002288000022880000,0xa0a0a0aa0a0a0a00000000000000000,0xa0a00a0aa0a00a0a0000000000000000,0xff00ffff00000000ff00ffff00000000,0xcc000000cc0000003300000033000000,0x20000000200000002000000020000000,0x33330000000000003333000000000000,0x22220000888800002222000088880000,0xf0f00f0f000000000000000000000000,0xaa000000aa000000aa000000aa000000,0x33000000cc00000033000000cc000000,0xc0c00c0cc0c00c0c0000000000000000,0xaaaa000000000000aaaa000000000000]
def wb3 : Array (BitVec 128) := #[0x33000000330000003300000033000000,0xf0f0f0f0000000000000000000000000,0xc0c0c0c0c0c0c0c00000000000000000,0xc0c0c0cc0c0c0c00000000000000000,0xcccc0000000000003333000000000000,0x88880000888800002222000022220000,0xcccc000000000000cccc000000000000,0x33cc000033cc00000000000000000000,0xaaaa0000aaaa00000000000000000000,0xa0a0000000000000a0a0000000000000,0x2020202000000000000000000000000,0xffccffccffccffccffccffccffccffcc,0x40400000000000004040000000000000,0x800080008000800000000000000000,0x22220000222200000000000000000000,0x20002000200020000000000000000000,0x10100000101000000000000000000000,0x20200000202000000000000000000000,0x44001100440011000000000000000000,0x22000000000000002200000000000000,0xf0f0000000000000f0f00000,0x20002000000000002000200000000000,0x80000000800000008000000080000000,0x44001100000000004400110000000000,0x40004000000000004000400000000000,0x44004400000000004400440000000000,0xc0c00000c0c000003030000030300000,0x30300000c0c0000030300000c0c00000,0x30c0000030c0000030c0000030c00000,0x44220000442200000000000000000000,0x44220000000000004422000000000000,0x22002200000000002200220000000000]
def wb4 : Array (BitVec 128) := #[0x44004400440044000000000000000000,0xf0000f00f0000f000000000000000000,0x22002200220022000000000000000000,0xff00ff00ff00ff00ff00ff00ff00,0xf000f000f000f0000000000000000000,0x22220000000000002222000000000000,0xc0c00000c0c00000c0c00000c0c00000,0x44440000000000004444000000000000,0xf000f00f000f0000000000000000000,0xff00ff0000000000ff00ff0000000000,0x44440000444400000000000000000000,0x10100000404000000000000000000000,0xfffffffff0f00000f0f00000f0f00000,0x50005000500050000000000000000000,0xa0000000a0000000a0000000a0000000,0xa000a000a000a0000000000000000000,0xa00a000000000000a00a000000000000,0x50500000505000000000000000000000,0xffff000000000000ffff0000,0x80008000000000008000800000000000,0x20202020202020200000000000000000,0x50000000500000005000000050000000,0x820082000000000000000000000000,0xa000a00000000000a000a00000000000,0x20022002000000000000000000000000,0x50005000000000005000500000000000,0x50500000000000005050000000000000,0xa00a0000a00a00000000000000000000,0xffffffffff00ff00ff00ff00ff00ff00,0x10100000000000001010000000000000,0x10100000000000004040000000000000,0xff00ff00000000ffffffff00000000]
def wb5 : Array (BitVec 128) := #[0x4040101000000000000000000000000,0x10100101000000000000000000000000,0x800080000000008000800000000000,0x880000008800000000000000000000,0x20020000200200000000000000000000,0x20200000000000002020000000000000,0x800000008000008000000080000000,0x40001000400010000000000000000000,0x88000000880000000000000000000000,0x20022002200220020000000000000000,0x20200202000000000000000000000000,0x10101010101010100000000000000000,0x20022002000000002002200200000000,0x40204020000000000000000000000000,0x40200000000000004020000000000000,0x40104010000000000000000000000000,0x40200000402000000000000000000000,0x40001000000000004000100000000000,0xa0a0a0a0000000000000000000000000,0xffffffffffff0000ffffffff00000000,0x88000000000000002200000000000000,0x40401010000000000000000000000000,0x20202020000000000000000000000000,0x20020000000000002002000000000000,0x88000000000000008800000000000000,0xff00ff0000000000ff00ff00000000,0xa0000000a000000000000000000000,0x88000000008800000000000000000000,0x10101010000000001010101000000000,0xa0a00000a0a000000000000000000000,0x1010101000000000000000000000000,0x40104010000000004010401000000000]
def wb6 : Array (BitVec 128) := #[0x410041000000000000000000000000,0x40401010404010100000000000000000,0x10101010000000004040404000000000,0x50405040504050405040504050405040,0xa008a008a008a008a008a008a008a008,0xa00a8008a00a8008a00a8008a00a8008,0x80800000000000008080000000000000,0xffffff00ff0fff00ff0fff00ff0fff00,0xff000000ff0000ffff0000ffff0000,0x8282000000000000000000000000,0x82000000000000008200000000000000,0xf0000000f0000000f0000000f0000000,0x40204020000000004020402000000000,0xff0000ffff000000ff0000ffff0000,0x4141000000000000000000000000,0x10100000404000001010000040400000,0x10100000101000004040000040400000,0x820082000000008200820000000000,0x800080008000808000800080008000,0x820082008200820000000000000000,0x20020000200200002002000020020000,0x40104010401040100000000000000000,0xffff00000000000000000000,0x40401010000000004040101000000000,0x10101010404040400000000000000000,0x40204020402040200000000000000000,0xcccc00000000000000000000,0xf0f000000000000000000000,0x41000000410000000000000000000000,0x20202020000000002020202000000000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x50504040505040405050404050504040]
def wb7 : Array (BitVec 128) := #[0x202020202020202020202020,0xa008a00800000000a008a00800000000,0x80000000800000002000000020000000,0x404010104040101040401010,0x220000008800000000000000000000,0xf0f00000f0f0f0f0f0f0f0f0,0x44004400000000000000000000000000,0x200000008000002000000080000000,0xa00a800800000000a00a800800000000,0xa008a008a008a0080000000000000000,0xa00a8008a00a80080000000000000000,0x22000000008800000000000000000000,0x20000200200002000000000000000000,0x22000000220000000000000000000000,0x10400000104000000000000000000000,0x800008008000080000000000000000,0x220000000000002200000000000000,0xa000a0000000000000000000000000,0x50504040505040400000000000000000,0x2020000202000000000000000000000,0x80000200000000008000020000000000,0x820000008200008200000082000000,0xa080a080a080a080a080a080a080a080,0x2222222222220000000000000000,0x10001000400040001000100040004000,0x22002200000000000000000000000000,0x220022000000002222222200000000,0x220022222222220000000000000000,0x220022442244220000000000000000,0x40100000401000004010000040100000,0x10001000100010004000400040004000,0x4040000404000000000000000000000]
def wb8 : Array (BitVec 128) := #[0x10000100100001000000000000000000,0xa000a000000000000000000000000,0x440011000000004444111100000000,0x440011444411110000000000000000,0x80020000000000008002000000000000,0x20200000101000000000000000000000,0x80028002000000000000000000000000,0x22220000000000000000000000000000,0xff00ff00ff000000ff00ff00ff00,0x40000100400001000000000000000000,0x44000000000000004400000000000000,0x500050005000500050005000,0x1111000000004444111100000000,0x40000000400000001000000010000000,0x1111444411110000000000000000,0x40400000000000001010000000000000,0x10400000000000001040000000000000,0xa0a00000a0a00000a0a00000,0x40400000101000000000000000000000,0x505000005050000050500000,0x50504040000000005050404000000000,0xa000000a000000000000000000000,0x880000000000008800000000000000,0x44001100000000000000000000000000,0x4000100400010000000000000000000,0x50405040504050400000000000000000,0x10001000000000001000100000000000,0x22000000880000000000000000000000,0x1000200100020000000000000000000,0xa00a0000a00a0000a00a0000,0x880000000000002200000000000000,0xa0000a000000000000000000000000]
def wb9 : Array (BitVec 128) := #[0x50405040000000005040504000000000,0x20000200100001000000000000000000,0x40014001000000000000000000000000,0x80080000800800000000000000000000,0x820000008200000000000000000000,0x400040008000800000000000000000,0xa000a000a000a000a000a000,0x4100410000000000000000000000,0x40000040400000400000000000000000,0x40010000400100000000000000000000,0x41000041000000000000000000000000,0xff00f000ff00f000ff00f000ff00,0x40000000100000004000000010000000,0x82000082000000000000000000000000,0xf0fffff00000000ffffffff00000000,0x2000200100010000000000000000000,0x1000100400040000000000000000000,0x1010000404000000000000000000000,0x50000000a000000000000000000000,0x4040000000000004040000000000000,0x820000000000008200000000000000,0x80008000800080000000000000000000,0x80080000000000008008000000000000,0x80000080000000008000008000000000,0x4040404000000000000000000000,0x10001000000000004000400000000000,0x4000100000000004000100000000000,0x2000200200020000000000000000000,0xccccc0c0ccccc0c0ccccc0c0cccc,0x2000200000000008000800000000000,0x10000000100000001000000010000000,0x400040400040000000000000000000]
def wb10 : Array (BitVec 128) := #[0x10000000100000004000000040000000,0x10000000400000001000000040000000,0x40100000000000004010000000000000,0x40400101000000000000000000000000,0x40100000401000000000000000000000,0x10001000400040000000000000000000,0xff000000000000ffffffff00000000,0xffffffffffccffccffffffff00000000,0xff00000000000000ff00000000000000,0x33003300000000ffffffff00000000,0xffffffff0000ffff0000000000000000,0xfffffff000000000fffffff00000000,0xf0f0000000000000f0f0000000000000,0xffffffff0f0fffff0000000000000000,0xff0000ffffffff0000000000000000,0xffff0000ffcc0000ffff000000000000,0xff0000ffffffff00ff000000ff0000,0xffff000000ff0000ffff000000ff0000,0xff00ff0000000000ff00ff00,0xffffff00ff00ff00ffff000000000000,0xcc00cc00cc00cc00cc00cc00cc00cc,0xffff000000000000ffff0000ffff0000,0xff00ff00ffffffff0000000000000000,0xff00ff000000000000000000000000,0x44220000000000000000000000000000,0x44440000000000000000000000000000,0x1010000101000000000000000000000,0x1010202000000000000000000000000,0x80000000008000008000000000800000,0x8080000000008080000000000000,0x410000410000000000000000000000,0x10000100400004000000000000000000]
def wb11 : Array (BitVec 128) := #[0x220022000000004422442200000000,0x80800202000000000000000000000000,0x4422442244220000000000000000,0x4422000000004422442200000000,0x402040204020402040204020,0xf0f00000000000000000000000000000,0xcccc0000000000000000000000000000,0xff00ffffff00ffff0000000000000000,0x3333000000000000,0xf0f000000000000000000000000,0x20000000800000002000000080000000,0x2020000101000000000000000000000,0x8200000000008200000000000000,0x80008008000800000000000000000,0x44000000440000000000000000000000,0x10001000100010000000000000000000,0x800000008000002000000020000000,0x80000000008000002000000000200000,0x20000000008000002000000000800000,0x2222000000002222222200000000,0xff000000000000ffff000000000000,0x500050000000000000000000000000,0x2020000000000008080000000000000,0xa000a000a0000000a000a000a000,0xf0f0f000f000f0000000000000000000,0xaaaa000000000000,0xaaaa0000aaaa0000aaaa000000000000,0xa0a00000a0a00000a0a0000000000000,0xaaaa0000000000000000000000000000,0xc0c00000c0c00000c0c0000000000000,0x50405040000000000000000000000000,0x500000505000005050000050500000]
def wb12 : Array (BitVec 128) := #[0x414100000000000000000000,0xa080a080a0800000a080a080a080,0x220000442200004422000044220000,0x41414100414141000000000000000000,0xc0c00000c0c00000c0c00000,0x41414040414140400000000000000000,0x442200004422000044220000,0x41404140414041400000000000000000,0x8282000000000000,0x82828200000000008282820000000000,0x88000000880000002200000022000000,0xcccc0000cccc00003333000000000000,0xa0a0a0a0a0a00000000000000000,0xa0a0808080808080a0a0808080808080,0xa000a000a000a000a000a000a000,0x33cc000000000000,0x30c0000030c0000030c0000000000000,0xcccc0000cccc00003333000033330000,0x30c0000030c0000030c00000,0xff00ff00ffffff0000000000ffff0000,0x222200002222000022220000,0x22220000020200000202000002020000,0x2200200022002000220020002200,0x2200220022002200220022002200,0xf0f0000000000000000000000000,0x4020402040204020402040204020,0xf000f000f000000000000000000000,0x200020002000200020002000,0x4400400044004000440040004400,0xff00ff00fff0fff0fff0fff0fff0fff0,0x88000000008000008000000000000000,0xffffffccf0800000f000000000000000]
def wb13 : Array (BitVec 128) := #[0xffffffffffffffffffffffffffffffff,0xf0f0000000000000000000000000000,0xf0f00f0cf08000000000000000000000,0x400040004000400040004000,0x10101000000000001000000000000000,0x220022002200220022002200,0x410040400000000000000000000000,0x220000202200002022000020220000,0xcccc0000c0800000c000000000000000,0x20022000000000002000000000000000,0x44441111444411114444111144441111,0x8280000000008000000000000000,0x40104000400000000000000000000000,0xa008a008000000000000000000000000,0x4400440044004400440044004400,0x88000000800000002000000000000000,0xaa00a00000000000aa00a00000000,0x440044004400440044004400,0x8080808000000000,0x82828080000000008282808000000000,0x404040400000000000000000,0x2020200000000008000000000000000,0x44004400040004000400040004000400,0x20022000200000000000000000000000,0x44220000040200000402000004020000,0x88000000008800002200000000220000,0x40204000400000000000000000000000,0xa00008008000000000000000000000,0x22000000008000002000000000000000,0xff33ff33ff33ff33ff00ff00ff00ff00,0xcccccccccccc0000cccccccccccc,0x220000008800002200000088000000]
def wb14 : Array (BitVec 128) := #[0x440000444400004444000044440000,0x40400101404001010000000000000000,0xf0f0000000f00000f0f0000000f00000,0xf00000f0f0000000f00000f0f00000,0x20200200100000000000000000000000,0x22000000220000002200000022000000,0x402000004020000040200000,0x44440000040400000404000004040000,0x44001100040001000400010004000100,0x440000404400004044000040440000,0x2000200000000a00aa00a00000000,0x404000004040000040400000,0x505050005050500000000000000000,0x20200000200000002000000000000000,0xa000a000a000a00000000000000000,0x10101000100000004000000000000000,0xa000aa00aa00a0000000000000000,0x10101000000000004000000000000000,0x4140400000000000000000000000,0xff000000ff000000ff000000ff000000,0xffffffffff00ff00ffffffffff00ff00,0xaa00a000aa00a0000000000000000,0xaa00a00000000a00aa00a00000000,0xffffffff00ff000000ff000000ff0000,0xa000000000000000a000000000000000,0xaa00aa00aa00a0000000000000000,0x820080000000008000000000000000,0x20202000000000002000000000000000,0xa0000000a00000000000000000000000,0xa000a000000000000000000000000000,0x820080008000008000000000000000,0x5000500050005000500050005000]
def wb15 : Array (BitVec 128) := #[0x4141414100000000000000000000,0x200200000000a00aa00a00000000,0xa00aa00aa00a0000000000000000,0x5000000050005000500050005000,0x2002a00aa00a0000000000000000,0x10100100400000000000000000000000,0xa000a00000000a00aa00a00000000,0xf0f0f0ff0f000000000000000000000,0x1010505050500000000000000000,0x50504040000000000000000000000000,0xf000f00f000000000000000000000,0xf0f0f00f000f0000000000000000000,0x40004000400000004000000000000000,0xa0000000a000a000a000a000a000,0x1010000000005050505000000000,0x100010000000005050505000000000,0x33330000cccc00003333000000000000,0x880000008800002200000022000000,0x30300000c0c000003030000000000000,0x33330000000000000000000000000000,0xc0c0000030300000c0c00000,0x41414140400000000000000000000000,0x40014000400000000000000000000000,0x100010505050500000000000000000,0x40401000400000000000000000000000,0x50505050505050505050505050505050,0x400010004000100040001000,0x5050505050500000000000000000,0x500050505050500000000000000000,0x500000505000000050000050500000,0x2020200100000000000000000000000,0xffccffcc0000000000000000]
def wb16 : Array (BitVec 128) := #[0xa00a0000000000000000000000000000,0xa0000000a0000a00a0000a00a0000,0xffffffffff00ff000000000000000000,0x410041410041000000000000000000,0xffccffcc000000000000000000000000,0xf0f00f0ff0f000000000000000000000,0xf0f00f00f0000f000000000000000000,0x10100101404004040000000000000000,0xcccc000000000000,0x10400000100000001000000000000000,0x82828282000000008282828200000000,0x40104000000000004000000000000000,0x10100100100000000000000000000000,0x10100101101001010000000000000000,0xcccc0000cccc0000cccc000000000000,0x20200202101001010000000000000000,0x10100000400000001000000000000000,0x40400000404000001010000010100000,0x33cc0000308000003000000000000000,0x80080000800800008008000080080000,0x10100000100000004000000000000000,0x22000000008800002200000000880000,0x10400000104000001040000010400000,0x2020202000000008080808000000000,0xa0000a00a0000a0000000000000000,0x40400000400000001000000000000000,0xf0000f00f000000000000000000000,0x40401000000000004000000000000000,0x22000000880000002200000088000000,0xf0f0f0f0f0f0f0f00000000000000000,0x41000041410000410000000000000000,0x40104010401040104010401040104010]
def wb17 : Array (BitVec 128) := #[0x2020202202020200000000000000000,0x5000500050000000500050005000,0x1010202101020200000000000000000,0x10101000400000001000000000000000,0x40401000400000004000000000000000,0x22000000800000002000000000000000,0x44224422442244224422442244224422,0x880000008800008800000088000000,0x40104000400000004000000000000000,0x20022002200220022002200220022002,0x505050000000000050505000000000,0x10101000400000000000000000000000,0x20200202202002020000000000000000,0x10101010101010104040404040404040,0x20200200200000000000000000000000,0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,0x82828280000000008000000000000000,0x200020402040204020402040204020,0x410041000000000000000000,0x40204000000000004000000000000000,0x88000000880000008800000088000000,0x10101010404040401010101040404040,0x800080008000008000000000000000,0x220000222200002222000022220000,0x80008000800000008000000000000000,0xc0c000003030000030300000,0xff000000ffff000000000000ffff0000,0x88000000800000008000000000000000,0x2020202101010100000000000000000,0x80028002000000008002800200000000,0x820080008000000000000000000000,0x80008000800080008000800080008000]
def wb18 : Array (BitVec 128) := #[0x40400100400000000000000000000000,0xa000a00a000a00000000000000000,0x40400000400000004000000000000000,0xaaaa00000000000000000000,0x20002000200000002000000000000000,0x440011004400110044001100,0x50500000000000000000000000000000,0x20202000200000000000000000000000,0x8200820000000000,0x40014001400140010000000000000000,0x2020200200000000000000000000000,0x22002200020002000200020002000200,0x202000002020000020200000,0x4040101000000004040101000000000,0xa0a000000000a0a0a0a000000000,0x50005000a000a00000000000000000,0x80080000800000008000000000000000,0x505050505050500000000000000000,0x4040101404010100000000000000000,0x220000402200004022000040220000,0x82000082000000008200008200000000,0x20020000200000002000000000000000,0x80028000000000008000000000000000,0x50000000000000005000000000000000,0xcccc0000c08000003000000000000000,0x44000000400000004000000000000000,0x33333333333333330000000000000000,0xa00a00000000a00aa00a00000000,0x40001000400000004000000000000000,0x33cc000033cc000033cc000033cc0000,0xaaaa0000a0800000a000000000000000,0xaaaa0000aaaa0000aaaa0000aaaa0000]
def wb19 : Array (BitVec 128) := #[0xf0f0f0c0f08000000000000000000000,0x33330000c08000003000000000000000,0x220000008000002000000000000000,0xa0000a00a0000000a0000a00a0000,0x80800200000000008000000000000000,0x50000000500000000000000000000000,0xa00a8008000000000000000000000000,0x500000005000005050000050500000,0x20002a00aa00a0000000000000000,0x10101000100000000000000000000000,0x1100400011004000110040001100,0xf0f0f0cf08000000000000000000000,0x22000000200000002000000000000000,0x330000ffff0000ffff0000ffff0000,0x40204000400000004000000000000000,0x44224400400000004000000000000000,0x880000008000002000000000000000,0x44000000440000004400000044000000,0x4040100000000004000000000000000,0x8282000000008282000000000000,0x500050000000005050505000000000,0xa00aa008a0000000a000000000000000,0xf0f0f0ff0f0f0f00000000000000000,0x500040008000000000000000000000,0x20022000200000002000000000000000,0xcccccccccccccccccccccccccccc,0x33330000cccc000033330000cccc0000,0x40400000100000004000000000000000,0x1010100400000000000000000000000,0x1010101404040400000000000000000,0x22222222222222222222222222222222,0x88000000008000002000000000000000]
def wb20 : Array (BitVec 128) := #[0x5050000000005050505000000000,0xcccc0000cccc0000cccc0000cccc0000,0xa0a0a080a0800000a000000000000000,0x20202000200000002000000000000000,0x444400004444000044440000,0xf0000000f00000f0f00000f0f00000,0x33cc000033cc000033cc000000000000,0x41000040400000000000000000000000,0xc0c00000c0c000003030000000000000,0x820082008200828200820082008200,0xa00080008000000000000000000000,0x505050000000005050505000000000,0x50005000000000000000000000000000,0x82808280000000008280828000000000,0xa0008008000000000000000000000,0x41414141414141410000000000000000,0xf0f0f0f0f0f000000000000000000000,0x33cc00000000000000000000,0xa00aa00aa00aa00aa00aa00aa00aa00a,0x80800202000000008080020200000000,0xff00ff00ff00ff0000000000000000,0x1100440011004400110044001100,0x88000000008800008800000000880000,0x44441100400000004000000000000000,0xa0a00000000000000000000000000000,0x880000008000008000000000000000,0x40400000101000004040000010100000,0xa0000a00a0000a00a0000a00a0000,0x22222200200000002000000000000000,0xf0f00f0ff0f00f0f0000000000000000,0x82000080000000008000000000000000,0x50505040500000005000000000000000]
def wb21 : Array (BitVec 128) := #[0x33cc0000000000000000000000000000,0x1010200100000000000000000000000,0x4040100400000000000000000000000,0x40200000400000004000000000000000]
def wordsGet (i : Nat) : Option (BitVec 128) :=
 if i<352 then
  if i<160 then
   if i<64 then
    if i<32 then
     wb0[(i-0)]?
    else
     wb1[(i-32)]?
   else
    if i<96 then
     wb2[(i-64)]?
    else
     if i<128 then
      wb3[(i-96)]?
     else
      wb4[(i-128)]?
  else
   if i<256 then
    if i<192 then
     wb5[(i-160)]?
    else
     if i<224 then
      wb6[(i-192)]?
     else
      wb7[(i-224)]?
   else
    if i<288 then
     wb8[(i-256)]?
    else
     if i<320 then
      wb9[(i-288)]?
     else
      wb10[(i-320)]?
 else
  if i<512 then
   if i<416 then
    if i<384 then
     wb11[(i-352)]?
    else
     wb12[(i-384)]?
   else
    if i<448 then
     wb13[(i-416)]?
    else
     if i<480 then
      wb14[(i-448)]?
     else
      wb15[(i-480)]?
  else
   if i<608 then
    if i<544 then
     wb16[(i-512)]?
    else
     if i<576 then
      wb17[(i-544)]?
     else
      wb18[(i-576)]?
   else
    if i<640 then
     wb19[(i-608)]?
    else
     if i<672 then
      wb20[(i-640)]?
     else
      wb21[(i-672)]?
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
def lb11 : Array Nat := #[1409,1413,1417,1421,1425,1429,1433,1437,1441,1445,1449,1453,1457,1461,1465,1469,1473,1477,1481,1485,1489,1493,1497,1501,1505,1509,1513,1517,1521,1525,1529,1533]
def lb12 : Array Nat := #[1537,1541,1545,1549,1553,1557,1561,1565,1569,1573,1577,1581,1585,1589,1593,1597,1601,1605,1609,1613,1617,1621,1625,1629,1633,1637,1641,1645,1649,1653,1657,1661]
def lb13 : Array Nat := #[1665,1669,1673,1677,1681,1685,1689,1693,1697,1701,1705,1709,1713,1717,1721,1725,1729,1733,1737,1741,1745,1749,1753,1757,1761,1765,1769,1773,1777,1781,1785,1789]
def lb14 : Array Nat := #[1793,1797,1801,1805,1809,1813,1817,1821,1825,1829,1833,1837,1841,1845,1849,1853,1857,1861,1865,1869,1873,1877,1881,1885,1889,1893,1897,1901,1905,1909,1913,1917]
def lb15 : Array Nat := #[1921,1925,1929,1933,1937,1941,1945,1949,1953,1957,1961,1965,1969,1973,1977,1981,1985,1989,1993,1997,2001,2005,2009,2013,2017,2021,2025,2029,2033,2037,2041,2045]
def lb16 : Array Nat := #[2049,2053,2057,2061,2065,2069,2073,2077,2081,2085,2089,2093,2097,2101,2105,2109,2113,2117,2121,2125,2129,2133,2137,2141,2145,2149,2153,2157,2161,2165,2169,2173]
def lb17 : Array Nat := #[2177,2181,2185,2189,2193,2197,2201,2205,2209,2213,2217,2221,2225,2229,2233,2237,2241,2245,2249,2253,2257,2261,2265,2269,2273,2277,2281,2285,2289,2293,2297,2301]
def lb18 : Array Nat := #[2305,2309,2313,2317,2321,2325,2329,2333,2337,2341,2345,2349,2353,2357,2361,2365,2369,2373,2377,2381,2385,2389,2393,2397,2401,2405,2409,2413,2417,2421,2425,2429]
def lb19 : Array Nat := #[2433,2437,2441,2445,2449,2453,2457,2461,2465,2469,2473,2477,2481,2485,2489,2493,2497,2501,2505,2509,2513,2517,2521,2525,2529,2533,2537,2541,2545,2549,2553,2557]
def lb20 : Array Nat := #[2561,2565,2569,2573,2577,2581,2585,2589,2593,2597,2601,2605,2609,2613,2617,2621,2625,2629,2633,2637,2641,2645,2649,2653,2657,2661,2665,2669,2673,2677,2681,2685]
def lb21 : Array Nat := #[2689,2693,2697,2701,2705,2709,2713,2717,2721,2725,2729,2733,2737,2741,2745,2749,2753,2757,2761,2765,2769,2773,2777,4098,4102,4106,4110,4114,4118,4122,4126,4130]
def lb22 : Array Nat := #[4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,4174,4178,4182,4186,4190,4194,4198,4202,4206,4210,4214,4218,4222,4226,4230,4234,4238,4242,4246,4250,4254,4258]
def lb23 : Array Nat := #[4262,4266,4270,4274,4278,4282,4286,4290,4294,4298,4302,4306,4310,4314,4318,4322,4326,4330,4334,4338,4342,4346,4350,4354,4358,4362,4366,4370,4374,4378,4382,4386]
def lb24 : Array Nat := #[4390,4394,4398,4402,4406,4410,4414,4418,4426,4430,4434,4438,4442,4446,4450,4454,30768,30800,30816,30832,30836,30840,30844,30864,30880,30896,30900,30904,30908,30912,30928,30932]
def lb25 : Array Nat := #[30936,30940,30944,30948,30952,30956,31024,31056,31104,31284,31300,31316,31324,31348,31356,31364,31380,31412,31420,31428,31436,31444,31452,31460,31468,31472,31856,31864,31868,31920,31928,31952]
def lb26 : Array Nat := #[31956,31960,31964,31976,31980,31988,32048,32088,32144,32348,32380,32412,32420,32444,32452,32460,32476,32484,32492,32504,44572,44620,44628,44636,44652,44660,44668,44700,44756,44764,44812,44828]
def lb27 : Array Nat := #[44844,44860,44868,44876,44884,44888,44908,44932,47152,47184,47216,47220,47224,47228,47280,47312,47376,47392,47396,47400,47408,47412,47416,47440,47444,47448,47456,47460,47464,47468,47488,47668]
def lb28 : Array Nat := #[47684,47732,47740,47796,47812,47828,47908,47924,47932,47940,47948,47956,47972,47980,47984,48240,48244,48248,48252,48304,48312,48340,48344,48408,48416,48424,48432,48440,48448,48464,48468,48472]
def lb29 : Array Nat := #[48480,48488,48492,48500,48756,48764,48956,48972,49004,49016,50184,50200,50248,50264,50312,50316,50328,50332,50344,50348,50360,50376,50380,50392,50396,50408,50412,50432,50440,50444,50456,50460]
def lb30 : Array Nat := #[50472,50476,50488,50496,50504,50508,50520,50536,50540,50560,50564,50828,50844,50876,50892,50956,50972,50988,51004,51020,51052,51076,51080,52376,52408,52440,52504,52508,52536,52568,52608,52624]
def lb31 : Array Nat := #[52628,52892,52924,52956,53020,53052,53124,53140,53144,53280,53408,53416,53424,53432,53472,53480,53536,53540,53544,53552,53556,53560,53600,53604,53608,53632,53636,53648,53652,53660,53796,53924]
def lb32 : Array Nat := #[53940,53948,53988,54048,54052,54064,54068,54116,54148,54164,54176,54312,54440,54456,54504,54568,54584,54632,54660,54676,54692,55472,55480,55504,55600,55604,55608,55632,55696,55724,55988,55996]
def lb33 : Array Nat := #[56004,56116,56124,56132,56196,56212,56240,56504,56632,56704,56720,56724,56756,57020,57148,57220,57272,57408,57472,57488,57536,57540,57544,57548,57552,57560,57568,57576,57580,57600,57616,57664]
def lb34 : Array Nat := #[57668,57672,57676,57680,57684,57688,57696,57728,57732,57744,57748,57788,58052,58060,58068,58076,58084,58088,58180,58188,58192,58196,58212,58216,58244,58260,58304,58560,58564,58568,58572,58584]
def lb35 : Array Nat := #[58600,58696,58700,58712,58728,58752,58768,58820,59076,59084,59108,59116,59212,59600,59608,59728,59732,59736,59776,59780,59792,59796,59852,60116,60124,60240,60244,60292,60308,60624,60632,60752]
def lb36 : Array Nat := #[60760,60800,60816,61148,61316,61664,61792,61824,61840,62180,62284,62308,62316,62340,62696,62824,63204,63212,63308,63340,4260110,4260114,4260118,4260126,4260130,4260134,4325642,4325646,4325650,4325654,4325658,4325662]
def lb37 : Array Nat := #[4325666,4325670,4325682,4325694,4329742,4329746,4329750,4329754,4329758,4329762,4329766,4329778,4329782,4329786,4329794,4329810,4329814,4391182,4391186,4391190,4391194,4391198,4391202,4391206,4395278,4395282,4395286,4395290,4395294,4395298,4395302,4395314]
def lb38 : Array Nat := #[4395318,4395322,4395326,4395346,4395350,4399374,4399378,4399382,4399386,4399390,4399394,4399398,4399410,4399414,4399418,4399422,4399434,4399438,4399442,4399446,4399450,4399458,4460850,4460854,4460858,4460862,4460866,4460870,4460882,4464946,4464950,4464954]
def lb39 : Array Nat := #[4464958,4464970,4464974,4464978,4464994,4469042,4469046,4469050,4469054,4469058,4469066,4469070,4469074,4469082,4469090,5308682,5308694,5308706,5308714,5308726,5308730,5374238,5378334,5378354,5439758,5439782,5443878,5443890,5443894,5443898,5447986,5447990]
def lb40 : Array Nat := #[5448010,5448014,5509426,5513522,5513526,5513550,5517618,5517642,5517646,5517654,5517662,6357266,6357290,6422798,6422802,6422806,6422810,6426894,6426898,6426902,6426906,6426930,6488330,6488334,6488338,6488342,6488346,6492430,6492434,6492438,6492442,6492466]
def lb41 : Array Nat := #[6492470,6492474,6492498,6492502,6496526,6496530,6496534,6496538,6496562,6496566,6496570,6496586,6496594,6496598,6496602,6558002,6562098,6562102,6562122,6562126,6566194,6566218,6566222,6566226,6566238,7405842,7471374,7471378,7471382,7471386,7471394,7471410]
def lb42 : Array Nat := #[7475470,7475474,7475478,7475482,7475506,7475510,7475514,7536910,7536914,7536918,7536922,7536930,7541006,7541010,7541014,7541018,7541042,7541046,7541050,7545102,7545106,7545110,7545114,7545118,7545138,7545142,7545162,7545166,7602486,7602490,7606578,7606582]
def lb43 : Array Nat := #[7606586,7610674,7610678,7610686,7610698,7610702,7614770,7614774,7614778,7614794,7614798,7614802,7614806,7614810,4429386034,4429390130,4429451570,4429455666,4429459762,4431483186,4431548722,4431556914,4432466226,4432531762,4432535858,4432597298,4432601394,4432601406,4432605490,4435677522,4436660546,4500619570]
def lb44 : Array Nat := #[4500623666,4500623682,4503765298,4503769394,4503769398,4503769402,4504813874,4504813886,4504817978,4504817986,4504953142,4508098866,4508102962,4508102966,4508102970,4564586770,4564652306,4564656398,4564656402,4564656406,4564656410,4567728434,4567732530,4567732546,4567798066,4568776978,4568842514,4568850702,4568850706,4568850710,4568850714,4569968946]
def lb45 : Array Nat := #[4570874162,4570878258,4570878262,4570878266,4570943794,4570943798,4570943802,4571922738,4571922750,4571926850,4571996466,4571996470,4571996474,4573036814,4573036818,4573036822,4573036826,4573040910,4573040914,4573040918,4573040922,4574163250,4575142194,4575142198,4576117042,4576117054,4576186674,4576190770,4576190774,4576190778,4576252210,4576256306]
def lb46 : Array Nat := #[4576256310,4576256314,4577100086,4577100090,4577165582,4577165586,4577165590,4577165594,4577169678,4577169682,4577169686,4577169690,4578283826,4578287922,4578287926,4578287930,4578353458,4578353462,4579262770,4634837298,4640149814,4640223538,4640223542,4640223562,4643225906,4643230002,4643230006,4643230010,4644278578,4644413746,4644413770,4645327154]
def lb47 : Array Nat := #[4646375730,4646375734,4647420210,4647424306,4647424310,4647489842,4647489846,4647489862,4647493938,4647493942,4647493946,4648403254,4648403258,4648538418,4648538422,4648538426,4648542514,4649586994,4649591090,4649591098,4650570034,4650635570,4650635574,4650635578,4650639666,4650639670,4650639678,5436092726,5436092730,5439238454,5439238458,5507252530]
def lb48 : Array Nat := #[5574361394,5649858866,5704528178,5708652850,5708722482,5708722486,5708722490,5708722506,5708722530,5711798578,5711855926,5711855930,5711855938,5711864114,5711868210,5712908606,5712916786,5712916790,5712916794,5712916810,5712916814,5712916834,5715013950,5716967730,5717102898,5717106994,5717107002,5719204146,5720117554,5720252722,5721235762,6509834550]
def lb49 : Array Nat := #[6778270002,6778270014,6778270022,6782320946,6782394674,6782394682,6782464306,6782464322,6782464330,6782464338,6782464346,6782464354,6784491826,6784557362,6784561458,6786584882,6786584886,6786584890,6786650418,6786650422,6786650426,6786658610,6786658614,6786658618,6786658622,6786658634,6786658638,6786658642,6786658650,6786658658,6788682034,6788682038]
def lb50 : Array Nat := #[6788682042,6788747574,6788755762,6788755766,6789730614,6789804338,6789804342,6789804346,6790709554,6790844722,6790844726,6790844730,6790844742,6790848818,6790848822,6790848826,6790848846,6791762226,6792941874,6792941878,6792945970,6793859378,6793859382,6793859386,6793994546,6794903858,6794977586,6794977590,6794977594,6795956530,6796022066,6796026162]
def lb51 : Array Nat := #[6797074738,6797074742,6797074746,6798053682,6798053686,6798053690,6798119218,6798119222,6798119226,6798123314,7652708658,7653830962,7721980214,7724994866,7792103730,7792169266,7799513394,7856062770,7864451378,7864455474,7864455478,7867601202,7867601206,7868645682,7868649778,7868715314,7868719410,7868719414,7870816562,7871795510,7871861042,4535694266674]
def lb52 : Array Nat := #[4535761375538,4538915492146,4538982601010,4608637407538,4612932514098,4677356884274,4681650942258,4686019166514,4686019305782,4686086275378,4686086349106,4686086349110,4686086349114,4742927556878,4742927556882,4742927556886,4742927556890,4747222524174,4747222524178,4747222524182,4747222524186,4755741085966,4820308341042,4820362866994,4824460558642,4826608042290,4827753087282,4828684366134,4828684366138,4828826902834,4828826902838,4828965241138]
def lb53 : Array Nat := #[4830903009586,4830974312754,5914379813170,5914452099382,5914452099386,5917601038642,5917668147506,5918746157366,5923036999994,7013963727170,7018182213938,7018249322802,7020329697586,7021478936882,7022548484402,7023483814194,7025631297842,7025769709874,7026776342834,7027778781490,7029926265138,7029997568306]
def labelsGet (i : Nat) : Option Nat :=
 if i<864 then
  if i<416 then
   if i<192 then
    if i<96 then
     if i<32 then
      lb0[(i-0)]?
     else
      if i<64 then
       lb1[(i-32)]?
      else
       lb2[(i-64)]?
    else
     if i<128 then
      lb3[(i-96)]?
     else
      if i<160 then
       lb4[(i-128)]?
      else
       lb5[(i-160)]?
   else
    if i<288 then
     if i<224 then
      lb6[(i-192)]?
     else
      if i<256 then
       lb7[(i-224)]?
      else
       lb8[(i-256)]?
    else
     if i<352 then
      if i<320 then
       lb9[(i-288)]?
      else
       lb10[(i-320)]?
     else
      if i<384 then
       lb11[(i-352)]?
      else
       lb12[(i-384)]?
  else
   if i<640 then
    if i<512 then
     if i<448 then
      lb13[(i-416)]?
     else
      if i<480 then
       lb14[(i-448)]?
      else
       lb15[(i-480)]?
    else
     if i<576 then
      if i<544 then
       lb16[(i-512)]?
      else
       lb17[(i-544)]?
     else
      if i<608 then
       lb18[(i-576)]?
      else
       lb19[(i-608)]?
   else
    if i<736 then
     if i<672 then
      lb20[(i-640)]?
     else
      if i<704 then
       lb21[(i-672)]?
      else
       lb22[(i-704)]?
    else
     if i<800 then
      if i<768 then
       lb23[(i-736)]?
      else
       lb24[(i-768)]?
     else
      if i<832 then
       lb25[(i-800)]?
      else
       lb26[(i-832)]?
 else
  if i<1280 then
   if i<1056 then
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
    if i<1152 then
     if i<1088 then
      lb33[(i-1056)]?
     else
      if i<1120 then
       lb34[(i-1088)]?
      else
       lb35[(i-1120)]?
    else
     if i<1216 then
      if i<1184 then
       lb36[(i-1152)]?
      else
       lb37[(i-1184)]?
     else
      if i<1248 then
       lb38[(i-1216)]?
      else
       lb39[(i-1248)]?
  else
   if i<1504 then
    if i<1376 then
     if i<1312 then
      lb40[(i-1280)]?
     else
      if i<1344 then
       lb41[(i-1312)]?
      else
       lb42[(i-1344)]?
    else
     if i<1440 then
      if i<1408 then
       lb43[(i-1376)]?
      else
       lb44[(i-1408)]?
     else
      if i<1472 then
       lb45[(i-1440)]?
      else
       lb46[(i-1472)]?
   else
    if i<1600 then
     if i<1536 then
      lb47[(i-1504)]?
     else
      if i<1568 then
       lb48[(i-1536)]?
      else
       lb49[(i-1568)]?
    else
     if i<1664 then
      if i<1632 then
       lb50[(i-1600)]?
      else
       lb51[(i-1632)]?
     else
      if i<1696 then
       lb52[(i-1664)]?
      else
       lb53[(i-1696)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 11)) % 2048)).getD 0
def vb0 : Array View := #[
⟨w 462,⟨69,by decide⟩,w 650,[w 109,w 186,w 241],3,hints 0xd91afb657c8d91afb65⟩,
⟨w 58,⟨13,by decide⟩,w 580,[w 88,w 117,w 111],3,hints 0x2cc596b39702cc596b39⟩,
⟨w 625,⟨26,by decide⟩,w 601,[w 70,w 266,w 366],3,hints 0x4d0d9db45722d0d9db45⟩,
⟨w 453,⟨25,by decide⟩,w 620,[w 88,w 115,w 237],3,hints 0x6cdd96b39702cdd96b39⟩,
⟨w 666,⟨20,by decide⟩,w 635,[w 300,w 108,w 274],3,hints 0x8d059d3456d4d059d345⟩,
⟨w 65,⟨21,by decide⟩,w 461,[w 88,w 165,w 113],3,hints 0xacd596b39702cd596b39⟩,
⟨w 212,⟨17,by decide⟩,w 597,[w 88,w 183,w 164],3,hints 0xcccd96b39702ccd96b39⟩,
⟨w 63,⟨22,by decide⟩,w 578,[w 70,w 108,w 75],3,hints 0xed059db45722d059db45⟩,
⟨w 172,⟨33,by decide⟩,w 425,[w 117,w 183,w 152],3,hints 0x10ccd98b3983cccd98b39⟩,
⟨w 575,⟨15,by decide⟩,w 568,[w 118,w 147,w 309],3,hints 0x12d35a535374ad35a5353⟩,
⟨w 56,⟨14,by decide⟩,w 492,[w 70,w 120,w 76],3,hints 0x14cf99db45722cf99db45⟩,
⟨w 169,⟨65,by decide⟩,w 439,[w 111,w 164,w 152],3,hints 0x16e25c3b8e842e25c3b8e⟩,
⟨w 191,⟨36,by decide⟩,w 523,[w 120,w 322,w 175],3,hints 0x18cfd9f34584ecfd9f345⟩,
⟨w 577,⟨69,by decide⟩,w 654,[w 365,w 277,w 257],3,hints 0x1ad91afb657a0d91afb65⟩,
⟨w 64,⟨12,by decide⟩,w 604,[w 70,w 177,w 167],3,hints 0x1ccf59db45722cf59db45⟩,
⟨w 213,⟨68,by decide⟩,w 428,[w 76,w 324,w 175],3,hints 0x1ee75cdba3850e75cdba3⟩,
⟨w 529,⟨20,by decide⟩,w 537,[w 269,w 271,w 75],3,hints 0x20c7989b2571ec7989b25⟩,
⟨w 536,⟨65,by decide⟩,w 443,[w 239,w 186,w 287],3,hints 0x22d91af36579ed91af365⟩,
⟨w 204,⟨37,by decide⟩,w 563,[w 120,w 174,w 173],3,hints 0x24d019f34584ed019f345⟩,
⟨w 564,⟨27,by decide⟩,w 571,[w 118,w 184,w 168],3,hints 0x26d49a535374ad49a5353⟩,
⟨w 221,⟨37,by decide⟩,w 475,[w 117,w 165,w 182],3,hints 0x28cd598b3983ccd598b39⟩,
⟨w 188,⟨36,by decide⟩,w 420,[w 282,w 157,w 72],3,hints 0x2ac798cb2582ac798cb25⟩,
⟨w 66,⟨21,by decide⟩,w 675,[w 70,w 174,w 176],3,hints 0x2cd019db45722d019db45⟩,
⟨w 551,⟨27,by decide⟩,w 665,[w 166,w 278,w 163],3,hints 0x2ed49a53536b4d49a5353⟩,
⟨w 217,⟨69,by decide⟩,w 442,[w 76,w 176,w 173],3,hints 0x30e79cdba3850e79cdba3⟩,
⟨w 193,⟨68,by decide⟩,w 504,[w 167,w 75,w 181],3,hints 0x32e7dcd3a3830e7dcd3a3⟩,
⟨w 394,⟨25,by decide⟩,w 431,[w 226,w 180,w 168],3,hints 0x34cdd96b39748cdd96b39⟩,
⟨w 215,⟨36,by decide⟩,w 539,[w 177,w 108,w 181],3,hints 0x36d059eb4582ad059eb45⟩,
⟨w 148,⟨69,by decide⟩,w 583,[w 111,w 113,w 182],3,hints 0x38e2dc3b8e842e2dc3b8e⟩,
⟨w 540,⟨27,by decide⟩,w 549,[w 362,w 115,w 283],3,hints 0x3acdd9733974acdd97339⟩,
⟨w 449,⟨64,by decide⟩,w 576,[w 265,w 75,w 323],3,hints 0x3ce7dcc3a37e0e7dcc3a3⟩,
⟨w 171,⟨68,by decide⟩,w 617,[w 367,w 112,w 72],3,hints 0x3edddba37d830dddba37d⟩
]
def vb1 : Array View := #[
⟨w 497,⟨25,by decide⟩,w 624,[w 368,w 286,w 163],3,hints 0x40cdd96b396b2cdd96b39⟩,
⟨w 533,⟨19,by decide⟩,w 444,[w 370,w 115,w 235],3,hints 0x42cdd963396aecdd96339⟩,
⟨w 531,⟨19,by decide⟩,w 592,[w 118,w 310,w 291],3,hints 0x44d3da535374ad3da5353⟩,
⟨w 544,⟨69,by decide⟩,w 586,[w 315,w 243,w 106],3,hints 0x46e2dc3b8e80ce2dc3b8e⟩,
⟨w 534,⟨22,by decide⟩,w 521,[w 318,w 272,w 238],3,hints 0x48c8189b256d4c8189b25⟩,
⟨w 210,⟨15,by decide⟩,w 566,[w 166,w 162,w 109],3,hints 0x4ad35a53536b4d35a5353⟩,
⟨w 194,⟨38,by decide⟩,w 465,[w 313,w 158,w 72],3,hints 0x4cd059f34582cd059f345⟩,
⟨w 207,⟨22,by decide⟩,w 528,[w 321,w 157,w 139],3,hints 0x4ec798ab25722c798ab25⟩,
⟨w 556,⟨65,by decide⟩,w 558,[w 236,w 113,w 170],3,hints 0x50e2dc338e808e2dc338e⟩,
⟨w 216,⟨70,by decide⟩,w 555,[w 325,w 139,w 72],3,hints 0x52e7dcdba3834e7dcdba3⟩,
⟨w 211,⟨65,by decide⟩,w 574,[w 109,w 292,w 150],3,hints 0x54d89afb657c8d89afb65⟩,
⟨w 480,⟨80,by decide⟩,w 466,[w 312,w 295,w 206],3,hints 0x56e81cfba37bae81cfba3⟩,
⟨w 209,⟨41,by decide⟩,w 474,[w 162,w 308,w 150],3,hints 0x58d45a6b537c4d45a6b53⟩,
⟨w 542,⟨64,by decide⟩,w 647,[w 296,w 220,w 298],3,hints 0x5ae81cbba37b4e81cbba3⟩,
⟨w 585,⟨64,by decide⟩,w 502,[w 76,w 297,w 290],3,hints 0x5ce71cdba3850e71cdba3⟩,
⟨w 596,⟨33,by decide⟩,w 670,[w 311,w 202,w 301],3,hints 0x5ed45a5b537c2d45a5b53⟩,
⟨w 208,⟨22,by decide⟩,w 532,[w 320,w 158,w 112],3,hints 0x60d059db456d8d059db45⟩,
⟨w 573,⟨33,by decide⟩,w 598,[w 147,w 260,w 262],3,hints 0x62d39a6b5385ad39a6b53⟩,
⟨w 659,⟨33,by decide⟩,w 612,[w 244,w 198,w 353],3,hints 0x64d41a63537fed41a6353⟩,
⟨w 447,⟨27,by decide⟩,w 610,[w 231,w 240,w 228],3,hints 0x66cdd973396b4cdd97339⟩,
⟨w 572,⟨68,by decide⟩,w 510,[w 303,w 363,w 106],3,hints 0x68dddba37d80adddba37d⟩,
⟨w 637,⟨70,by decide⟩,w 636,[w 304,w 305,w 190],3,hints 0x6ae7dcdba37eae7dcdba3⟩,
⟨w 591,⟨69,by decide⟩,w 631,[w 293,w 306,w 373],3,hints 0x6cd91afb657b6d91afb65⟩,
⟨w 589,⟨36,by decide⟩,w 626,[w 314,w 307,w 160],3,hints 0x6ed059eb457d8d059eb45⟩,
⟨w 546,⟨69,by decide⟩,w 673,[w 284,w 346,w 347],3,hints 0x70dddbab7d80cdddbab7d⟩,
⟨w 662,⟨19,by decide⟩,w 414,[w 348,w 184,w 187],3,hints 0x72d49a4b536aed49a4b53⟩,
⟨w 627,⟨49,by decide⟩,w 427,[w 349,w 364,w 201],3,hints 0x74d45a83537c6d45a8353⟩,
⟨w 535,⟨39,by decide⟩,w 437,[w 317,w 374,w 106],3,hints 0x76d41a6b53802d41a6b53⟩,
⟨w 515,⟨72,by decide⟩,w 422,[w 319,w 350,w 192],3,hints 0x78e81cdba37b8e81cdba3⟩,
⟨w 594,⟨68,by decide⟩,w 674,[w 280,w 255,w 160],3,hints 0x7ae7dcd3a37e6e7dcd3a3⟩,
⟨w 441,⟨17,by decide⟩,w 639,[w 369,w 180,w 187],3,hints 0x7ccdd95b396accdd95b39⟩,
⟨w 519,⟨66,by decide⟩,w 485,[w 351,w 139,w 161],3,hints 0x7ee7dccba37e4e7dccba3⟩
]
def vb2 : Array View := #[
⟨w 527,⟨64,by decide⟩,w 452,[w 289,w 261,w 170],3,hints 0x80dddb8b7d806dddb8b7d⟩,
⟨w 525,⟨64,by decide⟩,w 524,[w 256,w 112,w 161],3,hints 0x82dddb8b7d7e0dddb8b7d⟩,
⟨w 522,⟨33,by decide⟩,w 560,[w 49,w 52,w 54,w 50],5,hints 0x9cd45a835169ad45a83537c2d45a835169ad45a8353⟩,
⟨w 35,⟨5,by decide⟩,w 643,[w 58,w 65,w 221,w 148],5,hints 0x9ecd598b3565acd598b39702cd598b3565acd598b39⟩,
⟨w 553,⟨1,by decide⟩,w 632,[w 58,w 212,w 172,w 169],5,hints 0xa0ccd98b3365accd98b39702ccd98b3365accd98b39⟩,
⟨w 34,⟨4,by decide⟩,w 548,[w 64,w 63,w 215,w 193],5,hints 0xa2d059eb41676d059eb45722d059eb41676d059eb45⟩,
⟨w 33,⟨5,by decide⟩,w 622,[w 56,w 66,w 204,w 217],5,hints 0xa4d019f340676d019f345722d019f340676d019f345⟩,
⟨w 565,⟨6,by decide⟩,w 547,[w 248,w 207,w 188,w 216],5,hints 0xa6c798cb1e62ac798cb25722c798cb1e62ac798cb25⟩,
⟨w 543,⟨4,by decide⟩,w 552,[w 56,w 253,w 191,w 213],5,hints 0xa8cfd9f33f676cfd9f345722cfd9f33f676cfd9f345⟩,
⟨w 557,⟨6,by decide⟩,w 463,[w 254,w 208,w 194,w 171],5,hints 0xaad059f341676d059f3456d8d059f341676d059f345⟩,
⟨w 655,⟨64,by decide⟩,w 501,[w 46,w 57,w 59,w 45],5,hints 0xc4e81cfba0736e81cfba37b4e81cfba0736e81cfba3⟩,
⟨w 649,⟨9,by decide⟩,w 478,[w 210,w 245,w 209,w 211],5,hints 0xc6d45a6b51694d45a6b536b4d45a6b51694d45a6b53⟩,
⟨w 638,⟨1,by decide⟩,w 668,[w 35,w 29,w 28,w 19,w 22],7,hints 0x12acdd9ab37662cdd9ab3765acdd9ab37662cdd9ab39702cdd9ab37662cdd9ab3765acdd9ab37662cdd9ab39⟩,
⟨w 559,⟨5,by decide⟩,w 642,[w 61,w 8,w 37,w 42,w 36],7,hints 0x14ed919ab36662cc99ab3665acb99ab36662cc99cb396aed919ab36662cc99ab3665acb99ab36662cc99cb39⟩,
⟨w 505,⟨4,by decide⟩,w 671,[w 30,w 11,w 10,w 14,w 15],7,hints 0x1caf7d8f320632c6d8f320626c558f320632c6d92b256d4db18f320632c6d8f320626c558f320632c6d92b25⟩,
⟨w 426,⟨0,by decide⟩,w 663,[w 34,w 31,w 27,w 20,w 21],7,hints 0x22ed0da0b4367ad0da0b43676d0da0b4367ad0da0b45722d0da0b4367ad0da0b43676d0da0b4367ad0da0b45⟩,
⟨w 658,⟨1,by decide⟩,w 629,[w 26,w 8,w 12,w 16,w 13],7,hints 0x2aaf5599b34662cc999b3465acb999b34662cc99cb39702e0999b34662cc999b3465acb999b34662cc99cb39⟩,
⟨w 550,⟨1,by decide⟩,w 623,[w 33,w 25,w 24,w 18,w 17],7,hints 0x312d0da034367cd0da0343676d0da034367cd0da0345722d0da034367cd0da0343676d0da034367cd0da0345⟩,
⟨w 607,⟨17,by decide⟩,w 606,[w 43,w 37,w 92,w 95,w 104],6,hints 0x320d919bb3866acd99bb3865acb99bb3866acd99cb396aed919bb3866acd99bb3865acb99bb3866acd99cb39⟩,
⟨w 541,⟨68,by decide⟩,w 608,[w 36,w 98,w 132,w 40,w 97],6,hints 0x32ed95b23656eed95b23656bed95b23656c2d95b23657b4d95b23656eed95b23656bed95b23656c2d95b2365⟩,
⟨w 605,⟨18,by decide⟩,w 530,[w 83,w 124,w 96,w 81,w 103],6,hints 0x33cd9591323640c8591323626c5191323640c8592b256aed9591323640c8591323626c5191323640c8592b25⟩,
⟨w 401,⟨16,by decide⟩,w 600,[w 101,w 122,w 87,w 100,w 44],6,hints 0x34ad959132363cc7d91323626c519132363cc7d92b256acd959132363cc7d91323626c519132363cc7d92b25⟩,
⟨w 634,⟨18,by decide⟩,w 609,[w 90,w 123,w 93,w 89,w 79],6,hints 0x358d959132363cc7d9132362ac599132363cc7d92b256aed959132363cc7d9132362ac599132363cc7d92b25⟩,
⟨w 630,⟨68,by decide⟩,w 619,[w 84,w 99,w 136,w 78,w 82],6,hints 0x366d95b23656eed95b23656bed95b23656c2d95b236577cd95b23656eed95b23656bed95b23656c2d95b2365⟩,
⟨w 641,⟨18,by decide⟩,w 424,[w 43,w 134,w 80,w 102,w 44],6,hints 0x374d95a1b44682d09a1b44676cf1a1b44682d09a2b456aed95a1b44682d09a1b44676cf1a1b44682d09a2b45⟩,
⟨w 669,⟨64,by decide⟩,w 418,[w 85,w 94,w 129,w 40,w 91],6,hints 0x382d95b23656eed95b23656bcd95b23656c0d95b2365778d95b23656eed95b23656bcd95b23656c0d95b2365⟩,
⟨w 416,⟨0,by decide⟩,w 415,[w 0,w 1,w 6,w 3,w 5,w 4,w 2],10,hints 0x56cd95b2365644c8d9232563cc7d90321644c8d92325632c698db1c644c8d9232563cc7d90321644c8d92325626c518ab16644c8d9232563cc7d90321644c8d92325632c698db1c644c8d9232563cc7d90321644c8d923256aed95b2365644c8d9232563cc7d90321644c8d92325632c698db1c644c8d9232563cc7d90321644c8d92325626c518ab16644c8d9232563cc7d90321644c8d92325632c698db1c644c8d9232563cc7d90321644c8d92325⟩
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
⟨0,3,[w 109,w 186,w 241],hints 0x6bf1e9afc7c7c8f923e47a8f8d7df235f6c8f91b23e78f4fa1f3be47ced923d3647ced7db2b648f8d95b235f6c8f9e3e3e7⟩,
⟨1,3,[w 88,w 117,w 111],hints 0x65b07996c21702e0610c1e842cb5c0b2d662e0598b8783ce39c3b8170ecc60f33170ecb59cb31842ce598b2d662e1e10b87⟩,
⟨2,3,[w 70,w 266,w 366],hints 0x6772399dc8f722e4647c8e91ecedc8b3b686e45a1ba191ce8dd0b91742d0e47343742ceda2b4391ed15a1b3b686e8647ba1⟩,
⟨3,3,[w 88,w 115,w 237],hints 0x65b22596c8b702e0645c89916cb5c0b2d66ee059bb8c912e39c6381718cde44b37718cb59cb37916ce59bb2d66ee3245b8c⟩,
⟨4,3,[w 300,w 108,w 274],hints 0x6751f99d47f6d4daa3fc7e8fece9b533a682da9a0b778fcdf5bbb6a6eed063f3416eece9a2b418fed15a0b3a682dde3fb77⟩,
⟨5,3,[w 88,w 165,w 113],hints 0x65b1dd96c7a702e063d4778f4cb5c0b2d66ae059ab8b8eee39c5b81716cd63bb35716cb59cb358f4ce59ab2d66ae2e3d38b⟩,
⟨6,3,[w 88,w 183,w 164],hints 0x65b13196c52702e062944c8a4cb5c0b2d666e0599b89898e39c4b81712cce26333712cb59cb338a4ce599b2d666e2629389⟩,
⟨7,3,[w 70,w 108,w 75],hints 0x6771f99dc80722e464047e900cedc8b3b682e45a0b9f8fce8dcfb9173ed063f34173eceda2b41900d15a0b3b682e7e4039f⟩,
⟨8,3,[w 117,w 183,w 152],hints 0x66313198c5883d07a2c44c8b0cc60f33166707999c2489909a1241e848cce26333848cc59cb338b0ce599b316670922c424⟩,
⟨9,3,[w 118,w 147,w 309],hints 0x6950b5a542e74ae961742d85cd29d2b4a69ae95a6ba685aea5d33a574cd3616b4d74cd29a9b4d85cd4da6b4a69ae9a173a6⟩,
⟨10,3,[w 70,w 120,w 76],hints 0x67709d9dc28722e4614427850cedc8b3b67ce459f39b84ee8dcdb91736cfa13b3e736ceda2b3e850d159f33b67ce6e1439b⟩,
⟨11,3,[w 111,w 164,w 152],hints 0x70f149c3c588430862c4528b0e1e10b87713085c4c248a509a12421848e2629389848e1dc73898b0e39c4b877130922c424⟩,
⟨12,3,[w 120,w 322,w 175],hints 0x67d1b59f47484f09e3a46d8e8cfa13b3e67f09d9fc2a8db0b215427854cfe36b3f854cf9a2b3f8e8d159fb3e67f0aa3a42a⟩,
⟨13,3,[w 365,w 277,w 257],hints 0x6bf155afc587a0f422c4558b0d7de835f6c8f41b23d58aaf59eabd07aad922ab647aad7db2b648b0d95b235f6c8f562c3d5⟩,
⟨14,3,[w 70,w 177,w 167],hints 0x6770559dc18722e460c415830cedc8b3b67ae459eb9a82ae8dcd391734cf60ab3d734ceda2b3d830d159eb3b67ae6a0c39a⟩,
⟨15,3,[w 76,w 324,w 175],hints 0x7371bdcdc748510a23a46f8e8e6e1439b73b0a1cec2a8df0b215428854e7637b9d854e6dd1b9d8e8e8dceb9b73b0aa3a42a⟩,
⟨16,3,[w 269,w 271,w 75],hints 0x6271f589c8071ee3e4047d900c4dc7b1363ce3d8f39f8fae8dcfb8f73ec7a3eb1e73ec4d92b1e900c958f31363ce7e4039f⟩,
⟨17,3,[w 239,w 186,w 287],hints 0x6bd1e9af47b79ef3e3dc7a8f6d79e7b5e6c8f3db23d58f4f59eabcf7aad923d3647aad79b2b648f6d95b235e6c8f563dbd5⟩,
⟨18,3,[w 120,w 174,w 173],hints 0x67d1dd9f47c84f09e3e4778f8cfa13b3e68109da042b8ef0b215c27856d023bb40856cf9a2b408f8d15a033e6810ae3e42b⟩,
⟨19,3,[w 118,w 184,w 168],hints 0x695245a549374ae9649c91926d29d2b4a6a4e95a93a8922ea5d43a5750d4a48b52750d29a9b52926d4da934a6a4ea249ba8⟩,
⟨20,3,[w 117,w 165,w 182],hints 0x6631dd98c7c83d07a3e4778f8cc60f33166b0799ac258ef09a12c1e84acd63bb3584acc59cb358f8ce59ab3166b0963e425⟩,
⟨21,3,[w 282,w 157,w 72],hints 0x6331b58cc7482b0563a46d8e8c660ab1963d0558f41c8db0760e415838c7a36b1e838c6592b1e8e8c958f31963d0723a41c⟩,
⟨22,3,[w 70,w 174,w 176],hints 0x6771dd9dc7a722e463d4778f4cedc8b3b680e45a039e8eee8dcf39173cd023bb4073cceda2b408f4d15a033b680e7a3d39e⟩,
⟨23,3,[w 166,w 278,w 163],hints 0x6951ada546c6b4d6a3646b8d8d29ad34a6a4d69a93638d6d95b1b5a6c6d4a35b526c6d29a9b528d8d4da934a6a4d8e36363⟩,
⟨24,3,[w 76,w 176,w 173],hints 0x7371e9cdc7c8510a23e47a8f8e6e1439b73d0a1cf42b8f50b215c28856e7a3d39e856e6dd1b9e8f8e8dcf39b73d0ae3e42b⟩,
⟨25,3,[w 167,w 75,w 181],hints 0x735201cd48283106241480904e6a0c39a73f061cfc1c9010760e418838e7e4039f838e69d1b9f904e8dcfb9a73f0724141c⟩,
⟨26,3,[w 226,w 180,w 168],hints 0x65b24196c93748e9249c90926cb5d232d66ee919bba8920ea5d43a4750cde48337750cb59cb37926ce59bb2d66eea249ba8⟩,
⟨27,3,[w 177,w 108,w 181],hints 0x67b1f99ec8282b0564147e904cf60ab3d683055a0c1c8fd0760e415838d063f341838cf5a2b41904d15a0b3d6830724141c⟩,
⟨28,3,[w 111,w 113,w 182],hints 0x70f1e9c3c7c8430863e47a8f8e1e10b87717085c5c258f509a12c2184ae2e3d38b84ae1dc738b8f8e39c5b877170963e425⟩,
⟨29,3,[w 362,w 115,w 283],hints 0x65d2259748c74ae9646489918cb9d2b2e66ee959bba8912ea5d43a5750cde44b37750cb99cb37918ce59bb2e66eea2463a8⟩,
⟨30,3,[w 265,w 75,w 323],hints 0x731201cc4817e0fc240c80902e61f839873efc1cfbf9900ff5fcbf07f2e7e4039f7f2e61d1b9f902e8dcfb9873efe640bf9⟩,
⟨31,3,[w 367,w 112,w 72],hints 0x6e91bdba4748310623a46f8e8dd20c3746ef061bbc1c8df0760e418838dde37b77838dd1beb778e8df5bbb746ef0723a41c⟩
]
def nb1 : Array Node := #[
⟨32,3,[w 368,w 286,w 163],hints 0x65b1a996c6c6b2d663646a8d8cb5acb2d66ed659bb638d4d95b1b596c6cde353376c6cb59cb378d8ce59bb2d66ed8e36363⟩,
⟨33,3,[w 370,w 115,w 235],hints 0x6592259648a6aed5e45489914cb1abb2c66ed5d9bb63912d95b1b576c6cde44b376c6cb19cb37914ce59bb2c66ed8e45363⟩,
⟨34,3,[w 118,w 310,w 291],hints 0x6951a5a546c74ae96364698d8d29d2b4a69ee95a7ba78d2ea5d3ba574ed3e34b4f74ed29a9b4f8d8d4da7b4a69ee9e363a7⟩,
⟨35,3,[w 315,w 243,w 106],hints 0x70f155c3c5880d01a2c4558b0e1e03387717019c5c088ab02a04406810e2e2ab8b810e1dc738b8b0e39c5b877170222c408⟩,
⟨36,3,[w 318,w 272,w 238],hints 0x6271f989c806d4daa4047e900c4db5313640da9903798fcdf5bcb6a6f2c823f3206f2c4d92b20900c9590313640de640379⟩,
⟨37,3,[w 166,w 162,w 109],hints 0x694f89a53e46b4d69f23e27c8d29ad34a69ad69a6b5f7c4d95afb5a6bed35f134d6bed29a9b4d7c8d4da6b4a69ad7df235f⟩,
⟨38,3,[w 313,w 158,w 72],hints 0x67d1b99f47482d05a3a46e8e8cfa0b33e683059a0c1c8dd0760e416838d0637341838cf9a2b418e8d15a0b3e6830723a41c⟩,
⟨39,3,[w 321,w 157,w 139],hints 0x62b1b58ac71722e4638c6d8e2c55c8b1563ce458f39f8dae8dcfb9173ec7a36b1e73ec5592b1e8e2c958f31563ce7e38b9f⟩,
⟨40,3,[w 236,w 113,w 170],hints 0x70d1e9c347b8090123dc7a8f6e1a02386717011c5c088f502a04404810e2e3d38b810e19c738b8f6e39c5b867170223dc08⟩,
⟨41,3,[w 325,w 139,w 72],hints 0x7371c5cdc7483506a3a4718e8e6e0d39b73f069cfc1c8e30760e41a838e7e38b9f838e6dd1b9f8e8e8dcfb9b73f0723a41c⟩,
⟨42,3,[w 109,w 292,w 150],hints 0x6bf149afc587c8f922c4528b0d7df235f6c4f91b13e68a4fa1f33e47ccd8a293627ccd7db2b628b0d95b135f6c4f9a2c3e6⟩,
⟨43,3,[w 312,w 295,w 206],hints 0x73efd9cfbf97baf75fcbf67f2e7deeb9f740f75d03de7ecf81ef3dd7bce81fb3a07bce7dd1ba07f2e8dd039f740f79fcbde⟩,
⟨44,3,[w 162,w 308,w 150],hints 0x69b141a6c587c4f8a2c4508b0d35f134d6a2f89a8be68a0fa1f33e27ccd46283517ccd35a9b518b0d4da8b4d6a2f9a2c3e6⟩,
⟨45,3,[w 296,w 220,w 298],hints 0x72f219cbc877b4f6a43c8690ee5ded397740f69d03de90cf81ef3da7bce82433a07bce5dd1ba090ee8dd0397740f7a43bde⟩,
⟨46,3,[w 76,w 297,w 290],hints 0x7370fdcdc478510a223c3f88ee6e1439b7390a1ce42987f0b214c28852e721fb9c852e6dd1b9c88ee8dce39b7390a623c29⟩,
⟨47,3,[w 311,w 202,w 301],hints 0x697225a5c8d7c2f8646c8991ad2df0b4b6a2f85a8be6912fa1f33e17ccd4644b517ccd2da9b5191ad4da8b4b6a2f9a46be6⟩,
⟨48,3,[w 320,w 158,w 112],hints 0x6771b99dc6f6d8db237c6e8decedb633b682db1a0b778dcdf5bbb6c6eed06373416eeceda2b418ded15a0b3b682dde37b77⟩,
⟨49,3,[w 147,w 260,w 262],hints 0x69b131a6c5885b0b62c44c8b0d3616b4d69d0b5a742f8990c217c2d85ed3a2634e85ed35a9b4e8b0d4da734d69d0be2c42f⟩,
⟨50,3,[w 244,w 198,w 353],hints 0x69920da64847feffe42483908d31ffb4c6a0ffda840890702a043ff810d4241b50810d31a9b50908d4da834c6a102242408⟩,
⟨51,3,[w 231,w 240,w 228],hints 0x65d141974536b4d6a29c508a6cb9ad32e66ed699bb638a0d95b1b5a6c6cde283376c6cb99cb378a6ce59bb2e66ed8e29b63⟩,
⟨52,3,[w 303,w 363,w 106],hints 0x6e9151ba45880b0162c4548b0dd202b746ef015bbc088a902a04405810dde2a377810dd1beb778b0df5bbb746ef0222c408⟩,
⟨53,3,[w 304,w 305,w 190],hints 0x737115cdc477eafd623c4588ee6dfab9b73efd5cfbf988aff5fcbf57f2e7e22b9f7f2e6dd1b9f88ee8dcfb9b73efe623bf9⟩,
⟨54,3,[w 293,w 306,w 373],hints 0x6bf1c1afc747b6f6e3a4708e8d7dedb5f6c8f6db23df8e0f81efbdb7bed92383647bed7db2b648e8d95b235f6c8f7e3a3df⟩,
⟨55,3,[w 314,w 307,w 160],hints 0x67b17d9ec657d8fb232c5f8cacf5f633d682fb1a0bf98beff5fcbec7f2d062fb417f2cf5a2b418cad15a0b3d682fe632bf9⟩,
⟨56,3,[w 284,w 346,w 347],hints 0x6eb10dbac4880d01a24443890dd6033756ef019bbc0888702a04406810dde21b77810dd5beb77890df5bbb756ef02224408⟩,
⟨57,3,[w 348,w 184,w 187],hints 0x693245a4c926aed5e49491924d25abb496a4d5da9363922d95b1b576c6d4a48b526c6d25a9b52924d4da93496a4d8e49363⟩,
⟨58,3,[w 349,w 364,w 201],hints 0x6a1009a84087c6f8e04402810d41f1b506a2f8da8be6804fa1f33e37ccd46013517ccd41a9b51810d4da8b506a2f9a043e6⟩,
⟨59,3,[w 317,w 374,w 106],hints 0x69b13da6c588030062c44f8b0d3600b4d6a1005a840889f02a04401810d4227b50810d35a9b508b0d4da834d6a10222c408⟩,
⟨60,3,[w 319,w 350,w 192],hints 0x737119cdc477b8f7223c4688ee6dee39b740f71d03de88cf81ef3dc7bce82233a07bce6dd1ba088ee8dd039b740f7a23bde⟩,
⟨61,3,[w 280,w 255,w 160],hints 0x73518dcd4657e6fce32c638cae69f9b9a73efcdcfbf98c6ff5fcbf37f2e7e31b9f7f2e69d1b9f8cae8dcfb9a73efe632bf9⟩,
⟨62,3,[w 369,w 180,w 187],hints 0x65724195c926acd5a49490924cadab32b66ed599bb63920d95b1b566c6cde483376c6cad9cb37924ce59bb2b66ed8e49363⟩,
⟨63,3,[w 351,w 139,w 161],hints 0x7331c5ccc727e4fca394718e4e65f939973efc9cfbf98e2ff5fcbf27f2e7e38b9f7f2e65d1b9f8e4e8dcfb9973efe6393f9⟩
]
def nb2 : Array Node := #[
⟨64,3,[w 289,w 261,w 170],hints 0x6e31e5b8c7b80700e3dc798f6dc601b716ef00dbbc088f302a04403810dde3cb77810dc5beb778f6df5bbb716ef0223dc08⟩,
⟨65,3,[w 256,w 112,w 161],hints 0x6e31bdb8c727e0fc23946f8e4dc5f83716eefc1bbbf98deff5fcbf07f2dde37b777f2dc5beb778e4df5bbb716eefe6393f9⟩,
⟨66,4,[w 147,w 49,w 52,w 54,w 50],hints 0xd35f0be369b029f0c087c2d362c34d810fa1f43e67fed362c34d7ccf9a042e885af8616be169b161a6c586a0d41a8b51⟩,
⟨66,4,[w 49,w 52,w 653,w 54,w 50],hints 0xd35f0be369af86263e1898d362c34d8b0d41f0be26a0d35a83508b1021a83517fef85a8b4d6a2d462c3e66a2d41a8ae8⟩,
⟨66,4,[w 198,w 49,w 52,w 54,w 50],hints 0x1169f0c027c2d41f0be26a1021a8350810fa1f43e6802f9a2c2e96a1021a83e6906f8641be169ad35a84086a1021a8b51⟩,
⟨66,4,[w 49,w 52,w 54,w 435,w 50],hints 0xf85ffbe17fed35f0be369b161a6b507c2f89a84086a0d420434d6a0d42043517fef85a8be66a2d35a8ae96a0d45a8c08⟩,
⟨66,4,[w 434,w 49,w 52,w 54,w 50],hints 0xd35ffc0269ad42054086a0d35a8350810fa1f33ff69b161a6be66a1021a83e67c2f85a6c5869b161a84086a1021a8b51⟩,
⟨66,4,[w 106,w 49,w 52,w 54,w 50],hints 0xd35f0be369ad41f0be26a0d35a8350810fa1f0b5169ad45a8c586a0d45a8c087fef862c34d8b0d3604350810d41f3351⟩,
⟨66,4,[w 49,w 202,w 52,w 54,w 50],hints 0x1169f0be37c7029f0be27c50222c2e6912f8644be169ad35a83506a2fa1f33517ccd45a8be67ccd45a8be67ccd45a8be6⟩,
⟨66,4,[w 49,w 52,w 54,w 393,w 50],hints 0xffdf0bff7c2d35f0c0269b161a6b507c2ffda84086a0d35a82e66a2fa1f33517ccd45a8be669ad45a8be66a0d45a8be6⟩,
⟨66,4,[w 584,w 49,w 52,w 54,w 50],hints 0xd35f0be369b02a043e169b161a6c086a2fa1f335169ad45a8be67ccd45a8be67fef85a6c5869b161a83506a2f99a8be6⟩,
⟨66,4,[w 150,w 49,w 52,w 54,w 50],hints 0xd35ffc0269b029ffb5069ad41a84586a2f99f335169ad45a8be66a0d45a8be67c2f862c34d8b0d36043507ccd45f3351⟩,
⟨66,4,[w 392,w 49,w 52,w 54,w 50],hints 0x116a2c3e16a0f85f1350810d41a84086a2fa1f33517ccd45a8be66a0d45a8be6898f85a6b4d6a1021a84086a2f99a8be6⟩,
⟨66,4,[w 201,w 49,w 52,w 54,w 50],hints 0x116a2634d6a10220435069ad41a84086a2f99f335169ad45a8be66a0d45a8be67c2f862c34d810d42043507ccd45f3351⟩,
⟨66,5,[w 49,w 52,w 54,w 50],hints 0x9ad362634d099161f0be15e3162263e35e2d35f0b4d096d41ffb50095021f0be15c7021ffbe25c6d41f0b505cd021a6b4d5ccd422c350092d41a6b500910222c40808ed45f0b5108cf99ffbe85e4f99f0be65e4d45ffb515d2f99a6b4d5d2d462c35108ad45a6b51088f9a2c3e65d0f99a83505d0d4604351086d45a8351084f9a043e6⟩,
⟨67,5,[w 58,w 65,w 221,w 148],hints 0x596cb60f32d597085c0b815970860f421596cb5c0b2d578cc5c0b31578e1e0f387578e1dc0b87578cc60f331578e1d96b2d578cc610b31578cc596b31578e1e10b87570cd5c0b35570e2e3bb8b570e2dc0b8b570cd63bb35570e2d96b2d570cd63d335570cd596b35570e2e3d38b57109598b31570cd63e335570cd598b355710963e425⟩,
⟨68,5,[w 58,w 212,w 172,w 169],hints 0x57ecb60f32d57f085c0b8157f0860f42157ecb5c0b2d57acc5c0b3157ae1e0f38757ae1dc0b8757acc60f33157ae1d96b2d57acc610b3157acc596b3157ae1e10b87570ccdc0b33570e2626389570e25c0b89570cce26333570e2596b2d570cce29333570ccd96b33570e262938957109198b31570cce2c333570ccd98b335710922c424⟩,
⟨69,5,[w 64,w 63,w 215,w 193],hints 0x5a0cee0ab3b5a1061c8b915a10620ac185a0cedc8b3b57ccf5c8b3d57ce6a0ab9a57ce69c8b9a57ccf60ab3d57ce699db3b57ccf60c33d57ccf59db3d57ce6a0c39a58ad05c8b4158ae7e3f39f58ae7dc8b9f58ad063f34158ae7d9db3b58ad064034158ad059db4158ae7e4039f57d0719eb3d57cd064134157cd059eb4157d0724141c⟩,
⟨70,5,[w 56,w 66,w 204,w 217],hints 0x592cee13b3b5930a1c8b915930a213c28592cedc8b3b59acf9c8b3e59ae6e13b9b59ae6dc8b9b59acfa13b3e592e6d9db3b592cfa1433e592cf99db3e592e6e1439b582d01c8b40582e7a3bb9e582e79c8b9e582d023bb40582e799db3b582d023d340582d019db40582e7a3d39e5830ad9f33e582d023e340582d019f3405830ae3e42b⟩,
⟨71,5,[w 248,w 207,w 188,w 216],hints 0x598c560ab15599069c8b9159906a0ac1a598c55c8b155bcc65c8b195bce6e0ab9b5bce6dc8b9b5bcc660ab19598e6d8ab15598c660d319598c658ab19598e6e0d39b5c0c79c8b1e5c0e7e36b9f5c0e7dc8b9f5c0c7a36b1e598e7d8ab15598c7a38b1e598c798ab1e598e7e38b9f5bd0718cb195bcc7a3a31e5bcc798cb1e5bd0723a41c⟩,
⟨72,5,[w 56,w 253,w 191,w 213],hints 0x586cee13b3b5870a1c8b915870a213c28586cedc8b3b58ccf9c8b3e58ce6e13b9b58ce6dc8b9b58ccfa13b3e586e6d9db3b586cfa1433e586cf99db3e586e6e1439b582cfdc8b3f582e7636b9d582e75c8b9d582cfe36b3f582e759db3b582cfe37b3f582cfd9db3f582e7637b9d5830a99f33e582cfe3a33f582cfd9f33f5830aa3a42a⟩,
⟨73,5,[w 254,w 208,w 194,w 171],hints 0x5accee0b33b5ad061b636c5ad0620b4185accedb633b5accf9b633e5acdd20b3745acdd1b63745accfa0b33e5badd19db3b5bacfa0c33e5bacf99db3e5badd20c3745acd05b63415acdde373775acdddb63775acd06373415baddd9db3b5bad0637b415bad059db415badde37b775cf0719f33e5ced063a3415ced059f3415cf0723a41c⟩,
⟨74,4,[w 76,w 46,w 57,w 59,w 45],hints 0xe6ded3dd736ff5ed3f97b4e6e23b9b7f2f81f03de7e0e6e23b9b7bcf79fcae5850f6a143da73711dcdc4773ee7dd03a0⟩,
⟨74,4,[w 46,w 57,w 391,w 59,w 45],hints 0xe6ded3dd736f6a1fbda87ee6e23b9b88ee7ded3dc73ee6dcfb9f88efe5cfba07e0f69d039b740e8223bde740e7dd02e5⟩,
⟨74,4,[w 75,w 46,w 57,w 59,w 45],hints 0x112ded3f67b4e7ded3dc73efe5cfb9f7f2f81f03de7eaf7a23ad573efe5cfbde900f6a403da736e6dcfbf973efe5d03a0⟩,
⟨74,4,[w 46,w 57,w 59,w 389,w 45],hints 0xf69f83da7e0e6ded3dd73711dcdb9f7b4f71cfbf973ee7dfcb9b73ee7dfcba07e0f69d03de740e6dd02d573ee81d03f9⟩,
⟨74,4,[w 436,w 46,w 57,w 59,w 45],hints 0xe6df83f6736e7dfebf973ee6dcfb9f7f2f81ef3f073711dcdbde73efe5cfbde7b4f69cdc4773711dcfbf973efe5d03a0⟩,
⟨74,4,[w 190,w 46,w 57,w 59,w 45],hints 0xe6ded3dd736e7ded3dc73ee6dcfb9f7f2f81ed3a0736e81d044773ee81d03f97e0f6a23b9b88ee6dfcb9f7f2e7def3a0⟩,
⟨74,4,[w 46,w 220,w 57,w 59,w 45],hints 0x112ded3dd7baff5ed3dc7b8fe623ae490cf6a433da736e6dcfb9f740f81ef3a07bce81d03de7bce81d03de7bce81d03de⟩,
⟨74,4,[w 46,w 57,w 59,w 387,w 45],hints 0xfc1ed3f07b4e6ded3f673711dcdb9f7b4fc1cfbf973ee6dcfae4740f81ef3a07bce81d03de736e81d03de73ee81d03de⟩,
⟨74,4,[w 562,w 46,w 57,w 59,w 45],hints 0xe6ded3dd736ff5fcbda73711dcdbf9740f81ef3a0736e81d03de7bce81d03de7e0f69cdc4773711dcfb9f740f79d03de⟩,
⟨74,4,[w 192,w 46,w 57,w 59,w 45],hints 0xe6df83f6736ff5f839f736e7dcfc47740f79ef3a0736e81d03de73ee81d03de7b4f6a23b9b88ee6dfcb9f7bce81ef3a0⟩
]
def nb3 : Array Node := #[
⟨74,4,[w 384,w 46,w 57,w 59,w 45],hints 0x112e23bda73ef69ee39f7f2e7dcfbf9740f81ef3a07bce81d03de73ee81d03de87ef69cdb9b73efe5cfbf9740f79d03de⟩,
⟨74,4,[w 206,w 46,w 57,w 59,w 45],hints 0x112e1fb9b73efe5fcb9f736e7dcfbf9740f79ef3a0736e81d03de73ee81d03de7b4f6a23b9b7f2e7dfcb9f7bce81ef3a0⟩,
⟨74,5,[w 46,w 57,w 59,w 45],hints 0xc2e6e1fb9b0c111ded3da5c511e1fbdd5c4e6ded39b0bee7df839f0bcfe5ed3da5e6fe5f83dc5e6e7ded39f5c8fe5cdb9b5c8e7e23b9f0bae7dcdb9f0b8fe623bf90b6e81ed3a00b4f79f83e05d8f79ed3de5d8e81f83a05aaf79cdb9b5aae8223ba00b2e81cdba00b0f7a23bde5caf79cfb9f5cae81fcba00aee81cfba00acf79fcbde⟩,
⟨75,5,[w 210,w 245,w 209,w 211],hints 0x5c2d29f134a5c2f91ad35a5c2f91f13e45c2d29ad34a5c2d35ad34d5c2d7df135f5c2d7dad35f5c2d35f134d5c6d7da534a5c6d35f234d5c6d35a534d5c6d7df235f5b8d45ad3515b8d8a283625b8d89ad3625b8d46283515b8d89a534a5b8d46293515b8d45a53515b8d8a293625b8f99a6b4d5b8d462c3515b8d45a6b515b8f9a2c3e6⟩,
⟨76,4,[w 58,w 249,w 28,w 19,w 22],hints 0x65ae062b32d662e1dc3b3165acc598b877fee060232d812cc55d33166ee31c633765acdd9bb8c662cdd9bc5966f0255c337⟩,
⟨76,4,[w 251,w 58,w 28,w 19,w 22],hints 0x196c0a7fecb598b8770ecc596b31662e1d9bb8c718cdd96b3766ee3198b3766f165c0b818accb604b2d70ecc5c3b31718cddc6337⟩,
⟨76,4,[w 58,w 127,w 28,w 48,w 22],hints 0x1ffb81662e1dc3b316631662cb3165ae0604b2d65b02604b2d662cb598b8766ee31c633766f1595c337662cdd9bc5966acdd9bb8c⟩,
⟨76,5,[w 58,w 127,w 28,w 19,w 22],hints 0x15fbff7ff159c0b818acffdff866702e0598b81662e1dffb8770ee05c3b317fecc5c3c5670ecc55d33166315998b87574e1c32bff7ff025c0b81812ffe04864702e055c2b865b0262b32d812cc598aba70ee1d5d331663025c3b8766ee059bb8c7fee31c6381718cddffb37718ae1c63378accdd9bab866ee322b38c570cc598b378b2cdd9bb3166eaea2cc59718ae19ab37812cdd9bab866ee3204b8c⟩,
⟨76,4,[w 250,w 58,w 28,w 19,w 22],hints 0x205381808e0598b8770ecc5c3b31662e1d9bb8c718cddc633766ee3198b3766f16628381812e0596b2d662e1d98b8766ee319bb8c⟩,
⟨76,4,[w 58,w 130,w 28,w 48,w 19],hints 0x20232d65acc598b876631662cb31702cb604b2d70302604b8170ecc5c3b3165acdd9bb8c66f1415c337662cdd9bc5966ee31c6337⟩,
⟨76,5,[w 58,w 130,w 28,w 19,w 22],hints 0x196c5065b011614048091420232d0d2cb598c50662e1d5d38770f141c3b31574cc5c3b2d65acc602331662cb598b87808e1d5c2b8703026283810d10120240965acb604c0481219196b2d812e1dc3aba662cc55d38770f02598b3166eae19bb8c8a0e31c62b8718cde28337718cb596b37808cdd9bb2d66ee320238c570cc598b378b2cdd9bb3166eaea2cc5966eae19bb8c812e31c62b8718cde04b37⟩,
⟨76,4,[w 411,w 29,w 28,w 19,w 22],hints 0x196b81808cb598b8770ecc596b31662e1dc0c0970314196c0965b15998c596630259bb8c718cdd96b3766ee3198b3766f1659ab37⟩,
⟨76,5,[w 58,w 29,w 28,w 48,w 19,w 22],hints 0x32d702afdffb81808cb598b8770ecc596b31662e1d98c598b2cc5c0c097021a596c0965a1995c40981219198c596630259bb8c718cdd96b3766ee319b86b570cdd98b3766f1659ab37⟩,
⟨76,6,[w 58,w 29,w 28,w 19,w 22],hints 0x57ecb5ffb2d585011c0b8157f011ffc040d8cb5c0b2d574cc5c0b31574e1dffb87574e1dc0b87574cc5ffb31574e1d96b2d574cc602331574cc596b31574e1e02387570ae1c0b8157102627409571025c0b815701aa27450570ae196b2d5710262ac0957102596b2d57019e2ac5657102598b31570aea2cc59570ae198b315710262cc09570cddc0b37570e31ffb8c570e31c0b8c570cddffb37570e3196b2d570cde02337570cdd96b37570e320238c570ae198b31570cde2cb37570cdd98b37570aea2cc59570ae15c335570cde04b37⟩,
⟨76,4,[w 65,w 29,w 263,w 19,w 22],hints 0x65ae0603b2d898e062932d66ae2dc5b3565acd59ab8b66b1655c33566ee31c633765acdd9bb8c66f1657d33766acdd9bc09⟩,
⟨76,4,[w 247,w 65,w 29,w 19,w 22],hints 0x196c0780ecb59ab8b716cd596b3566ae2d9bb8c718cdd96b3766ee319ab3766f025c0b8180ecb603b2d716cd5c5b35718cddc6337⟩,
⟨76,4,[w 65,w 29,w 133,w 48,w 22],hints 0x20038165ae062cb2d65b01e2cb2d66ae2dc5b3566b02604b3565acd59ab8b66ee31c633766f01d5e337662cdd9bb8c66acdd9bc09⟩,
⟨76,5,[w 65,w 29,w 133,w 19,w 22],hints 0x165c0080101dc0b8180f00203870702e0437c4c899165c0b818b31320106e702e06a02ba65b16603b2d66ae059ab8b898e2dc5b81716cd62633571701dc5b35574cd59ac0766ae2d5d38b716ae1c5b358b2cd59aab866ae2e2cb8b66ee059bb8c800e31c6381718cde00337718af1c633780ecdd9babc66ee3203b8c718be998b378b2cdd9bafa66ee322cb8c574cd59ab37812cdd9bb3566eaea04c09⟩,
⟨76,4,[w 371,w 65,w 29,w 19,w 22],hints 0x201381804e059ab8b716cd5c5b3566ae2d9bb8c718cddc633766ee319ab3766f02601381804e0596b2d66ae2d9ab8b66ee319bb8c⟩,
⟨76,4,[w 65,w 29,w 110,w 48,w 19],hints 0x20332d702cb62cb2d70300a2cb8165acd59ab8b66b02604b3566ae2dc5b3565acdd9bb8c66f0095e33766ee31c633766acdd9bc09⟩,
⟨76,5,[w 65,w 29,w 110,w 19,w 22],hints 0x196c0265b01969c0680d00a0332d0e6cb6a62ba703166013810e514a2945965acb62cc5280e1b996b2d66b0099ab8b574e2dc5c02716cd55d335716cb596b358a4cd59ab2d66ae2e2938b66aae19ab8b8b2e2dc5ab8716cd62cb3566eaf19bb8c804e31c62bc718cde01337718cb596b3780ccdd9bb2d66ee320338c66ebe99bb8c8b2e31c62fa718cde2cb37574cd59ab37812cdd9bb3566eaea04c09⟩,
⟨76,4,[w 588,w 29,w 28,w 19,w 22],hints 0x196b8180ccb5c0c0070300996c0665b01d9ab8b716cd596b3566ae2e04b3566b0259bb8c718cdd96b3766ee3198b3766acdd9bc09⟩,
⟨76,5,[w 65,w 29,w 28,w 48,w 19,w 22],hints 0x32d702b2e0038180ccb5c0c597021cd96c5965a1c15d4598b21b99ab8b716cd596b3566ae2d9ac09812cd604b3566b0259bb8c718cdd96b3766ee319b875578cdd98b3766acdd9bc09⟩,
⟨76,6,[w 65,w 29,w 28,w 19,w 22],hints 0x596cb60032d5a7019c0b8159701a004060eccb5c0b2d574ae9c0b8157516600400575165c0b815741d200402574ae996b2d5751660340657516596b2d5741c603407570cd5c0b35574e2e2638b570e2dc0b8b574cd626335570e2d96b2d574cd629335570cd596b35574e2e2938b5710255c409574cd62cb35570cd55c3355750262cc09578cddc0b37578e320038c578e31c0b8c578cde00337578e3196b2d578cde03337578cdd96b37578e320338c5f4be97d3315f4cde2cb37574ae99ab35570cde04b37570cdd9ab37574aea04c09⟩,
⟨76,4,[w 567,w 35,w 29,w 19,w 22],hints 0x65ae060232d66ae2dc5b3565acd59ab8b66ee31c633765acdd9bb8c66acdd9bc09662e1dc3b3165acc598b8766acc59ac0866ecc59bc59⟩,
⟨76,5,[w 35,w 249,w 29,w 28,w 19,w 22],hints 0x196b818a4cb598b8770ecc596b31662e1d9ab8b716cd596b3566ae2d98b3566b161ffb81808cb43c331574cc60433566ee31c633765acdd9bb8c662cdd9bc5966acdd9b86466eb697d337⟩,
⟨76,5,[w 251,w 35,w 29,w 28,w 19,w 22],hints 0x196bfe7fecb598b8770ecc596b31662e1d9ab8b716cd596b3566ae2d98b3566b1619bb8c718cdd96b3766ee3198b3766f1659ab3766e195c0b818a4cb60232d70ecc5c3b31716cd5c5b35718cddc6337⟩,
⟨76,4,[w 35,w 127,w 130,w 28,w 48],hints 0x66316a2c331716ffe2b38b70ecc5c5b3166b01228335662cd59ab8766ae2f46b3566f14a2ab37662cdd9bc5966ee31c633766acdd9bb8c⟩,
⟨76,5,[w 35,w 127,w 130,w 28,w 19,w 22],hints 0x89914a2907b662e1dc3b3170ecc598b87702e2dc5c528ace2dc3b31716cc59ac4c8a0cd596b35662cd59ab8766ae2ec8b3566ee31c6337718cdd9bb8c662cdd9bc5966ee31c633766acdd9bb8c⟩,
⟨76,5,[w 35,w 127,w 29,w 28,w 48,w 22],hints 0x7fee0598b8770ecc598c588b0cc5c2b8b7161edc5c528ace2d98b8b66316196b81584cb596c04b5acb598b2d662e1d9ab3566ee31c633766f14a2ab37662cdd9bc59716cdd9b86665acdd9bb8c⟩,
⟨76,6,[w 35,w 127,w 29,w 28,w 19,w 22],hints 0x2cb7feffe29381703149ffbff0fae05c0b31702cc5c3bff70ee1dc0b87662ffd98b878a4e1d98aba662cc62933170eae9c3ab8702e05c5c4c716e2dc0b8b0f91322638b570e2d5fc528a4ae15c456570cc598b8b8b0e2dc5b31662aea2c4580f4ffdffac2702e05613ff7fe1e5c0b81a74ae196afa8a4cb55d331662ae9c3b87574cc598aba70ee1e86abf66abe9c5b3566ee059bb8c7fee31c6381718cddffb377191e9c63378a4cdd9bc7a66ee322938c936cc598b378b0cdd9bb3166eaea2c459936e2dc5b37936cdd9bb8b66eae24d867718be9c6337936cdd9bafa66ee324db8c⟩,
⟨76,5,[w 250,w 35,w 29,w 28,w 19,w 22],hints 0x1ff381808e0598b8770ecc5c3b31662e1d9ab8b716cd5c5b3566ae2d98b3566b1619bb8c718cddc633766ee3198b3766f1659ab3766e1a2263817fee0596b2d662e1d98b8766ae2d9ab8b66ee319bb8c⟩
]
def nb4 : Array Node := #[
⟨76,5,[w 35,w 130,w 29,w 28,w 48,w 19],hints 0x808cb596b31662e1d98c588b0cc596b3566a1ed9ac4c8a0cd598b3566b161c0b2d57ecb5c0bffb88e05c3b3170ecc5c5b3565acdd9bb8c66f13227337662cdd9bc5966acdd9b86966ee31c6337⟩,
⟨76,6,[w 35,w 130,w 29,w 28,w 19,w 22],hints 0x32d898cb6022d38090122640465a20196b31898cc5c3aba70ee1e26387662ae998b8765acb598c04662cc596b3170f011c3b35570cd56144c898ae15c450570cb596b358a4cd59ab2d66a1f229452570cc598b358b0cd59ab3166aaea2c458a8eae1c0afa898e043fc04808afd96b2d57f0120207965acb55d38770eae998b31574e1dc3aba662cc68bac2716be99ab3566f1dd9bb8c898e31c6477718cde26337718cb596b37808cdd9bb2d66ee320238c962cc598b378b0cdd9bb3166eaea2c459962cd59ab37962cdd9bb3566eae25886a66ebe99bb8c962e31c62fa718cde58b37⟩,
⟨76,4,[w 407,w 35,w 28,w 19,w 22],hints 0x65ae060232d662e1dc3b3165acc598b8766ee31c633765acdd9bb8c662cdd9bc5966ae2dc5b3565acd59ab8b662cd59ac0866ecd59bc09⟩,
⟨76,5,[w 35,w 29,w 263,w 28,w 19,w 22],hints 0x196b81808cb598b8770ecc596b31662e1e263818a4cb62c33166ae2dc5b3565acd59ab8b662cd59ac0866a2095c33566ee31c633765acdd9bb8c662cdd9b86e66eb697d33766acdd9bc09⟩,
⟨76,5,[w 247,w 35,w 29,w 28,w 19,w 22],hints 0x196c04808cb598b8770ecc596b31662e1d9ab8b716cd596b3566ae2d98b3566b0219bb8c718cdd96b3766ee3198b3766e1bd9ab3766f025c0b81808cb60232d70ecc5c3b31716cd5c5b35718cddc6337⟩,
⟨76,4,[w 35,w 29,w 133,w 110,w 48],hints 0x70f01203b8766301201331662e1f48b3166b02a0433566ae2dc5b35662cd59ab8b66f0120333766ee31c6337662cdd9bb8c66acdd9bc09⟩,
⟨76,5,[w 35,w 29,w 133,w 110,w 19,w 22],hints 0x7ff01202085702e1dc3c0480ee1d98bff804cc596b31662e1ecdb3166ae2dc5b35716cd59ab8b66ae2dc5b35662cd59ab8b66ee31c6337718cdd9bb8c66ee31c6337662cdd9bb8c66acdd9bc09⟩,
⟨76,5,[w 35,w 29,w 133,w 28,w 48,w 22],hints 0x7fee05c1b8770e215c3c0480ee1d96b81584cb596c04b62cb598b3166ae2dc5b3566b0220433570ecd59ac0865acd59ab8b66ee31c633766f0120333770ecdd9b87065acdd9bb8c66acdd9bc09⟩,
⟨76,6,[w 35,w 29,w 133,w 28,w 19,w 22],hints 0x2cb7feffe02381703011ffc0410ee05c0aba702e05c3bff70ee1dc0b8710cffdffb87574e1d5fc04808ae95d407109132262c2702e056144c89820dc0b81a80ae996afa808cb688abf662be9c3b3166ae059ab8b898e2dc5b81716cd626335717011c5b35574cd59ac0466ae2d5d38b810e1dc3b35574cd59ab8766b0215d408716ae1c5b35574cd59aab866ae2d5d38b66ee059bb8c7fee31c6381718cddffb37719085c6337808cdd9bc2166ee320238c948e1dc3b37948cdd9bb8766eaea52071718be9c6337948cdd9bafa66ee325238c948cd59ab37810cdd9bb3566eaea04409⟩,
⟨76,5,[w 371,w 35,w 29,w 28,w 19,w 22],hints 0x1ffb817fee0598b8770ecc5c3b31662e1d9ab8b716cd5c5b3566ae2d98b3566b0219bb8c718cddc633766ee3198b3766e1c99ab3766f025ffb817fee0596b2d662e1d98b8766ae2d9ab8b66ee319bb8c⟩,
⟨76,5,[w 35,w 29,w 110,w 28,w 48,w 19],hints 0x808cb596b3166221598bff804cc5c0b2d57ecb5c0bffb90e05c3b3165acd59ab8b66b02204335662cd59ac0866ae2dc5b3565acdd9bb8c66effe00337662cdd9b87366ee31c633766acdd9bc09⟩,
⟨76,6,[w 35,w 29,w 110,w 28,w 19,w 22],hints 0x32d7fecb6022d3809011ffc0465a22996b31574cc5613ff7feae95d402574cb596b31808cc598b2d66221a02404a98ae9c0afa7fee0444c528a4afd96b2d57f14a2908365acb68dac270ebe998b3166affd9ab8b574e2dc5bff716cd55d335716cb596b358a4cd59ab2d66ae2e2938b810cc598b35574cd59ab3166b0215d40866aae19ab8b574e2dc5ab8716cd55d33566f0799bb8c7fee31c641e718cddffb37718cb596b37808cdd9bb2d66ee320238c970cc598b37970cdd9bb3166eaea5c07466ebe99bb8c970e31c62fa718cde5c337970cd59ab37810cdd9bb3566eaea04409⟩,
⟨76,3,[w 423,w 29,w 19,w 22],hints 0x65ae0603b2d66ae2dc5b3565acd59ab8b66ee31c633765acdd9bb8c66acdd9bc09⟩,
⟨76,4,[w 587,w 29,w 28,w 19,w 22],hints 0x196b81808cb598b8770ecc596b31662e1d9ab8b716cd596b3566ae2d98b3566b1659bb8c718cddc633766ecb44633766ecc604b37⟩,
⟨76,3,[w 406,w 28,w 19,w 22],hints 0x65ae060332d662e1dc3b3165acc598b8766ee31c633765acdd9bb8c662cdd9bc09⟩,
⟨76,4,[w 29,w 405,w 28,w 19,w 22],hints 0x196b8180ccb598b8770ecc596b31662e1d9bb8c718cddc633766ecb62cb3766ae2dc5b3565acd59ab8b662cd59ac0966e2399bb35⟩,
⟨76,5,[w 224,w 29,w 28,w 19,w 22],hints 0x65affd96c04702e06023ff808cb5c0b2d662e0598b877fee1dc3b8170ecc5ffb3170ecb596b31808cc598b2d662e1e0238766ae059ab8b898e2dc5b81716cd626335716cb596b358a4cd59ab2d66ae2e2938b812cc598b358b2cd59ab3166b0262cc0966ee059bb8c7fee31c6381718cddffb37718cb596b37808cdd9bb2d66ee320238c11ecc598b378b2cdd9bb3166e1d62cc5911acd59ab37812cdd9bb3566e1ae04c09⟩,
⟨76,5,[w 224,w 29,w 28,w 48,w 19,w 22],hints 0x32d702b2dffb81808cb598b8770ecc596b31662e1d98c598b2cc59ab8b716cd596b3566ae2d9ac09812cd598b3566b0259bb8c718cdd96b3766ee317d337662cdd9bc5966acdd9bc09⟩,
⟨76,5,[w 421,w 35,w 29,w 28,w 19,w 22],hints 0x196b818a4cb598b8770ecc596b31662e1dc0c0870313196c0865b14998c586630219bb8c718cdd96b3766ee3198b3766f16612b3766f025c0c4c702ffd96c5265b01198c586631619ab3566ebe99b86b⟩,
⟨76,5,[w 404,w 35,w 29,w 28,w 19,w 22],hints 0x196b81808cb5c0bff702ffd96c0465b0119ab8b716cd596b3566ae2e0433566b0219bb8c718cdd96b3766ee323e33766f1659ab3766f025c0bff702ffd96c0465b01198b3166b0219ac0866ebe99b875⟩,
⟨76,6,[w 35,w 29,w 28,w 48,w 19,w 22],hints 0x32d57ecb561381702b095facbaa6afdffafa702e06922c2808be996b2d662e0598b875a6e1dc3b8170ecc44533170ecb596b31596cc598b2d662e1c43b87662ae998c581271622c2ba8b0cc441b3166ae059ab8b5a6e2dc5b81716cd440335716cb596b35596cd59ab2d66ae2c3eb8b66aae19ac08125022042b8810cd43cb35810cc598b358b0cd59ab3166b0222c40866ee059bb8c98ae31c6381718cde62b37718cb596b3798acdd9bb2d66ee3262b8c66ebe99b89198a24262afa5f4cde62b3798acc598b378b0cdd9bb3166e1da2c45998acd59ab37810cdd9bb3566e1b204409⟩,
⟨76,7,[w 35,w 29,w 28,w 19,w 22],hints 0x596cb5ffb2d5a7011c0b81597011ffc04128cb5c0b2d574cc5c0b315a6e1dffb87574e1dc0b87116cc5ffb31574e1d96b2d596cc602331574cc596b31110e1e02387570cd5c0b355a6e2e2638b570e2dc0b8b102cd626335570e2d96b2d596cd629335570cd596b350fce2e2938b57102198b31574cd62c335570cd598b355750222c4085f4cddc0b375f4e31ffb8c5f4e31c0b8c5f4cddffb375f4e3196b2d5f4cde023375f4cdd96b375f4e320238c5f4be998b315f4cde2c3375f4cdd98b375f41de2c4595f4be99ab35570cde04337570cdd9ab375701b604409⟩,
⟨77,4,[w 385,w 8,w 37,w 42,w 36],hints 0x7c2d5df23576aed7dafbe16bef923e35f66cd5dad336656cd99b3e5660cd99b3616aed91b24786c8f9d9732e6bed91993326c8cd97d336⟩,
⟨77,5,[w 8,w 246,w 105,w 37,w 42,w 36],hints 0x3e16aef91abb576bed7df0b5f7c8af23bb578eed5d9732e664cc9abb646c91e1b23e77ced91afb646c8f9db2096570d919b3576b4cda1133666cf95c433666cd855c33666cadd9ab36⟩,
⟨77,6,[w 8,w 246,w 37,w 42,w 36],hints 0x56ecb9f0b2e56ef91abb5756ef91f0b5d56ecb9abb2e56ecc9abb3256ed7df0b5f56ed7dabb5f56ecc9f0b32578d7d9732e596cc9f2332578cc99733212ed7df235f56eaddabb5756ed923bb6456ed91abb6456eade3bc78570d919732e570f9e3d3e7570f9d9732e570d923d364570f9d99332570d923e364570d9199332570f9e3e3e756ecd9c133656eaddabb5756eaddc135a56ecd9abb3656eae19732e56ecd9f233656ecd99733656eaddf23e556eae19933256ecd9afb3656ecd99933656eaddafb615f4be97d3355f4cd9b2336⟩,
⟨77,5,[w 148,w 8,w 105,w 37,w 42,w 36],hints 0x3e86aef91abb656cad7df0b5f7c8af241b57906d5d9732e664cc99b3576b4cd9c5b3666ce2dc3b3666cd85c5b3666ce2dc13646c8f9df3b64710d91b235f6c8b0169b646c8cd9c5b36⟩,
⟨77,6,[w 148,w 8,w 37,w 42,w 36],hints 0x56ecb9f0b2e56ef91abb5756ef91f0b5d56ecb9abb2e56ecc9abb3256ed7df0b6556ed7dabb5f56ecc9f0b32578d7d9732e596cc9f2332578cc997332132d7df235f56ecd9d2b3656ee2dabb5756ee2dd2b5a56ecd9abb3656ee2d9732e56ecd9f233656ecd99733656ee2df238b56f0959933256ecd9afb3656ecd99933656f095afb615f4be97d3825f4d91abb64580d9210b64580f9d9732e580f9e10be7580d919732e580f9dc3b88578d9199332578d91c3b64580f9d9933256ed91c5b6456eadd9b33656eaddc5b8b56ed919b336⟩,
⟨77,5,[w 8,w 105,w 37,w 397,w 42,w 36],hints 0x3e16aef91abb576c8d91c13647cef9db23576bed7df0b5f7c8af1b235f6c8e223c3578f0d5d9732e5f4d919933266cd5dad336716cd99b38b716cd99b36470ecd99b361716cd99b38b⟩,
⟨77,5,[w 61,w 8,w 664,w 37,w 42,w 36],hints 0x196b576bacb598b5f6becc596b31662d7e3bb578f4cb63e33166ad5dad33565acd59ab8b662cd59ab6166aadd5c3356aed91b2382694cb59732e69acc5993326c8be9603646a0cd59b336⟩,
⟨77,5,[w 396,w 61,w 8,w 37,w 42,w 36],hints 0x196be47c8cb598b5f6becc596b31662d7d9ab8b716cd596b3566ae2d98b3566ad8641b646c91e1a532d65ccb9a6b31664cc9a833566ccd9abb577c8cb5f232d6becc5afb31716cd5c5b356c8b01b22fa⟩,
⟨77,4,[w 61,w 8,w 105,w 189,w 178],hints 0x6bef934ab5f662f91f1b31662d7daeb3166af91f2b3566ad7db0b35672ce59ab8b6c8fa1f3b646cad95b238869acc5993326a0cd59b336⟩,
⟨77,5,[w 61,w 8,w 105,w 189,w 42,w 36],hints 0x7c2f91f209e6aed7dafbe4596d7d98be17c6cc596b31662d7ecdb3166ae2dc5b35716cd59ab8b66ad7db0b35662cd59ab8b7c2d91b241f6c8f9df3b646bed91b238869acc5993326a0cd59b336⟩
]
def nb5 : Array Node := #[
⟨77,5,[w 61,w 8,w 105,w 37,w 178,w 36],hints 0x7c2d5dadb5f6be279afbe4578d7d96b576bacb596be4b62cb598b3166ad5dad33566af91f2b3570ecd59ab6165acd59ab8b6aed91b23826c8f9df3b646bed91b2388694cb59732e6a0cd59b336⟩,
⟨77,6,[w 61,w 8,w 105,w 37,w 42,w 36],hints 0x2cb7c2f85f23576aef91f0be4140d5dababc6aed5dafbe16bed7dabb5f13ef85f0b5f578d7d65be47c8af15e2bc13b1de3bab76aed5d5bc778ee271abb57a80af196afa7c8cb688acb662be9afb3166ae059ab8b6aed5dc5b816b4cd5abb35717085c5b357c8cd59ac2166ae2df238b84ae1dc3b356becd59ab8766b095afb61716ae1c5b3556ecd59aab866ae2d5bb8b132d5dabb64702d91b23576c9291c0b826c8f91b23e7842f9df3be47ced9210b647ced7dafb6470ed91b235f6c8f9dc3b886c9291b24a45f4be84dca4580d917d3646c8d41a84a466acd44bb5066cd919ab36⟩,
⟨77,5,[w 590,w 61,w 8,w 37,w 42,w 36],hints 0x1f0b577c2d5d98b5f6becc5afb31662d7d9ab576b4cd5c5b3566ae2d98b3566ad85abb646c8e09b23e77ced91a6b31664cc9a833566ccd9f0b577c2d5d96b2d662d7d98b5f66ae2d9ab8b7ced91f3b64⟩,
⟨77,5,[w 61,w 8,w 189,w 37,w 178,w 42],hints 0x7c8cb596b3166227998be17c6cc5abb2d6bacb5abbe1b90d5dafb3165acd59ab8b66af85f1335662cd59ac2566ad5dad335694cb59732e6c8f9df3b6469acc5993326aed91b23826a0cd59b336⟩,
⟨77,6,[w 61,w 8,w 189,w 37,w 42,w 36],hints 0x32d7c2cb5f22b77c8f91f0be465a28d96b31578cc55bbe17c2add5bbe3578cb596b317c8cc598b2d66227df23e4a98af1abafa7c2d5c5147a8f4b2d96b2d5971ea3d09c65acb68dab76bebe998b3166b0799ab8b7c2e2dc5c1e716cd5f0b35716cb596b357c8cd59ab2d66ae2df238b84acc598b3556ecd59ab3166b0955bc2566aadd9ab8b56ee2dc5ab7716cd55bb3556ef85f0b6483cd91b23e16c92e20f41f6c8d29a53e765acb5f3b4a65cd9196b2e7ced35a6b64662cc5b234d664f9d98b327cf2e1f3b645f4d91b24b86c8f9d7d3e76c8d41a84b866acd55bb5066cd919ab36⟩,
⟨77,5,[w 273,w 61,w 8,w 37,w 42,w 36],hints 0x196b576bacb5abbe16aef8596be465af919ab576b4cd596b3566ae2e12b3566b095abb646c8e09a532d65ccb9f3b646c8f9da833566ccd9abbe16aef8596be465af9198b3166b0959ac256c8f9db23e7⟩,
⟨77,6,[w 61,w 8,w 37,w 178,w 42,w 36],hints 0x32d596cb55bb576aeadd5bb5daa6b2df0afa6aed5e922b77c8be996b2d662d5d98b5f56ed7dafb576becc451b316becb596b31596cc598b2d662d7c5035f662af198c7c14b1f23e2bc8f8cc44e33166ae059ab8b6aed5dc5b816b4cd5abb35716cb596b3556ecd59ab2d66ae2d5bb8b66aadd9ac2556f09612ab784acd55bb3584acc598b356becd59ab3166b095afb6156ed5dabb64702d91b23576c9315c0b826c8d29a53e765acb5f3b4a65cd9196b2e6c9315b23e75f4f9df3cc57ced917d3647ced35a6b64662cc5b234d664f9d98b326c8d41a84c566acd55bb5066cd919ab36⟩,
⟨77,7,[w 61,w 8,w 37,w 42,w 36],hints 0x596cb5f0b2d56ef91abb5756ef91f0b5d14ccb5abb2d578cc5abb3156ed7df0b5f56ed7dabb5f148cc5f0b31578d7d96b2d596cc5f2331578cc596b31142d7df235f56ecd5c0b3556ee2dabb5756ee2dc0b5a56ecd5abb35570e2d96b2d56ecd5f2335570cd596b3556ee2df238b57109598b3156ecd5afb35570cd598b3556f095afb615f4269abb575f4d91c0b645f4d91abb645f4be9c0b825f4d91a534a5f4f9d96b2d5f4f9da532e5f4d9196b2e5f4f9da6b4d5f4d9198b315f4d91a6b325f4f9d98b325f4d91a83505f4be99ab355f4261a83365f4d919ab36⟩,
⟨78,4,[w 11,w 382,w 10,w 14,w 15],hints 0x62adb238b15636dd9bb31b62ac6d8db767aedb1ed3157bec6d5db1b640de5bcb2062ac8190379636c8190474640f7d60b20⟩,
⟨78,4,[w 503,w 11,w 10,w 14,w 15],hints 0x18abe07aec558db766ecc6d8ab1b636dd9903796f2c818ab20640de58db206411d1b636c8e2c55efb156ecc6dbb31b6f2c81bcb20⟩,
⟨78,4,[w 11,w 288,w 10,w 53,w 15],hints 0x1ebb6c636dd9bb31b6371d23a31b62adb1efb1562af7defb15636c558db76640de5bcb206411c560b20636c819047463cc8190379⟩,
⟨78,5,[w 11,w 288,w 10,w 14,w 15],hints 0x161bd77af1c5b636c8e2f5deb8aa6d8db18db6c636dd9ebb766ecdb1bb31b7aec6dbb4716ecc6d5db1b6371c58db76576dd854bd77aef7db636c7bef5def8a86d8db15dabb62af7e38b157bec6d8dabb6ecdd95db1b636f7dbb376640db1903797aede5bcb6c6f2c81ebb206f2b05bcb208e2c81902c1640de638b79576c6d8db208e8c819031b640aee3a4746f2b058f3207bec81902c1640de5efb79⟩,
⟨78,4,[w 495,w 11,w 10,w 14,w 15],hints 0x1f036c7b4db18db766ecc6dbb31b636dd9903796f2c81bcb20640de58db206411d23736c7bedb18ab15636dd98db76640de590379⟩,
⟨78,4,[w 11,w 281,w 10,w 53,w 14],hints 0x1ed31562ac6d8db766371d23a31b6d8c55efb156d8f7defb6c6ecc6dbb31b62ac81903796411b960b20636c8190474640de5bcb20⟩,
⟨78,5,[w 11,w 281,w 10,w 14,w 15],hints 0x18ac6e62af69633da7b51b9ed31515ac558dc6e636dd95f3766ed1b9bb31b57cc6dbb31562ac6ded31b636c558db767b4dd95f2be6d8f7e3736c158f69ed3df62ac55efbda7be2a18ab157bedd9bb2bb636c6d5db766ecf7d8db1b640b05903798dcde5bcac16f2c82373206f2c558ab207b4c8190315640de5ed37957cc6d8db208e8c819031b640afa3a474640b05903797bede5bcac16f2c81efb20⟩,
⟨78,4,[w 267,w 195,w 10,w 14,w 15],hints 0x18ab6c7b4c558db766ecc6d8ab1b636dd9b63df6d91b98abdf62b1c58dc74636f7d903796f2c818ab20640de58db206411d18f320⟩,
⟨78,5,[w 11,w 195,w 10,w 53,w 14,w 15],hints 0x3156d8b0debb6c7b4c558db766ecc6d8ab1b636dd98dc748e8c6db63df6d82b58abdf62a2a95dbdf7be2a18dc74636f7d903796f2c818ab20640de5900af582c818db206411d18f320⟩,
⟨78,6,[w 11,w 195,w 10,w 14,w 15],hints 0x586c55ebb1558cf69b636c586f69ebbda160c55b631557cc6db631b57cdd9ebb7657cdd9b637657cc6debb1b57cdd98ab1557cc6ded31b57cc6d8ab1b57cdd9ed37657caf9b636c57cf7e36bdf57cf7db636c57c2ba36c6e57caed8ab1557cf7e37bdf57cf7d8ab1557c2ae37c7157cf7d8db1b57caee3a47457caed8db1b57cf7e3a3df582c81b6320582de5ebb79582de5b6379582c81ebb20582de58ab15582c81ed320582c818ab20582de5ed37957caf98db1b57cc823a32057cc818db2057cafa3a47457caf960b1e57cc81efb20⟩,
⟨78,4,[w 11,w 10,w 489,w 14,w 15],hints 0x62adb20d3157aedb1ed315636dd9bb31b62ac6d8db76636f7d5db1b640de5bcb2062ac8190379640f7d60b20636c819041c⟩,
⟨78,4,[w 488,w 11,w 10,w 14,w 15],hints 0x18abe07aec558db766ecc6d8ab1b636dd9903796f2c818ab20640de58db20641071b636c834c55efb156ecc6dbb31b6f2c81bcb20⟩,
⟨78,4,[w 11,w 10,w 276,w 53,w 15],hints 0x1ebb6c62adb1efb1562af7defb15636dd9bb31b6370695db1b632c6d8db76640de5bcb206410720e32062ac8190379636c819041c⟩,
⟨78,5,[w 11,w 10,w 276,w 14,w 15],hints 0x1663d77af069b636c834f5deb8b46d8db059bd77aef7db636c7bef5def8b26d8db15dabb62af7e0d315636db18db767aedd9bb36c6ecc6debb1b6ecaedbb31b834c6d8dabb636dda0d3766ecaed8cb1b7bec6d8dabb636dd9efb76640db1903797aede5bcb6c6f2c81ebb206f3069bcb20582c819041a640de560b796f2b05bcb207bec81902c1640de5efb79838c6d8db20576c819031b64107160c1c⟩,
⟨78,4,[w 494,w 11,w 10,w 14,w 15],hints 0x1f036c7b4db18db766ecc6dbb31b636dd9903796f2c81bcb20640de58db206410720b36c7bedb18ab15636dd98db76640de590379⟩,
⟨78,4,[w 11,w 10,w 242,w 53,w 14],hints 0x1ed3156d8c55efb156d8f7defb6c62ac6d8db766370595db1b636dd9bb31b62ac81903796410720e320640de5bcb20636c819041c⟩,
⟨78,5,[w 11,w 10,w 242,w 14,w 15],hints 0x18ac1662af69683da7b5059ed31516ec555dabb6d8f7e0b36c16cf69ed3df62ac55efbda7be2c98ab15636aed8db7682cdd9bb2bb6ecc6e0b31b6ecc558ab1b7b4c6d8db15636dd9ed376636aed8db767bedd9bb2bb6ecc6defb1b64105990379582de5bcc166f2c8160b206f2c558ab207b4c8190315640de5ed379640b05903797bede5bcac16f2c81efb20838c6d8db20576c819031b64107160c1c⟩,
⟨78,4,[w 275,w 11,w 223,w 14,w 15],hints 0x18ab6c7b4c55b63df6d90598abdf62b069903796f2c818ab20640de60e320640f7d8db766ecc6d8ab1b636dd98cb1b640c6d9041c⟩,
⟨78,5,[w 11,w 10,w 223,w 53,w 14,w 15],hints 0x3156d8b31ebb6c7b4c55b63df6d82dd8abdf62a2d15dbdf7be2c98db766ecc6d8ab1b636dd98d8b9576c6d8cb1b640de5bcb2062ac81903796410720e320838c81903df636c819041c⟩,
⟨78,6,[w 11,w 10,w 223,w 14,w 15],hints 0x598c55ebb155a0f69b636c598f69ebbda174c55b6315576aedb636c576f7e0abdf576f7db636c5762e20ac16576aed8ab15576f7e0c3df576f7d8ab155762d60c41a576c6db631b576dd9ebb76576dd9b6376576c6debb1b576dd98ab15576c6ded31b576c6d8ab1b576dd9ed376576aed5db199e2c6defb1b582c81b6320582de5ebb79582de5b6379582c81ebb20582de58ab15582c81ed320582c818ab20582de5ed37957707160c1c9e2c81efb20576c815db20577071efbdf5770718db1b576c815db20576c818db2057707160c1c⟩,
⟨78,6,[w 188,w 11,w 10,w 14,w 15],hints 0x586cedebb3b598f69b636c586f69ebbda598cedb633b576c65b6319576dd9ebb76576dd9b6376576c65ebb19576dd99db3b576c65ed319576c659db19576dd9ed376582c79b631e582de5ebb79582de5b6379582c79ebb1e582de59db3b582c79ed31e582c799db1e582de5ed3795770718cb19576c7a3a31e576c798cb1e5770723a41c576b320ac16576f7db636c576f7e0abdf576aedb636c5fcbf97f315a84f7d9db15576f7d8cb1b576aed9f31b576aed8cb19a84f7d9f33e576f7d8f320576aeda0b20576b058f31ea7cf7da0b41⟩,
⟨78,6,[w 171,w 11,w 10,w 14,w 15],hints 0x598c55ebb1558cf69c8b9158cf69ebbda5acc55c8b1557cc6dc8b1b57cdd1ebb7457cdd1c8b7457cc6debb1b57cdd18ab1557cc6ded31b57cc6d8ab1b57cdd1ed374582c81c8b20582dddebb77582dddc8b77582c81ebb20582ddd8ab15582c81ed320582c818ab20582ddded37757d0718db1b57cc823a32057cc818db2057d0723a41c600c018036ca9cf7dc8b6c57cb5a0c41a992f7d8ab1557cf7e0c3df57caed8ab1557cf7dba37657caed8db1b57caedba374a9cf7d8db1b57cf7dbbb7957caf99032057cb05bbb77a96f7d90320⟩,
⟨78,4,[w 593,w 30,w 11,w 10,w 14],hints 0x626c658cb74626c798f377632c798f41c676c4d8ab1567cc658db1b682c79903206d4c4ded3136e8c65ba3196eec79bbb1e6d4e45b636c⟩,
⟨78,5,[w 30,w 599,w 11,w 10,w 14,w 15],hints 0x1ebb6a7b4da9b53746e8f65ba3da7badd1b53776eef61bbbda7b8dddba3776ef0705f36a58cda989b13632c658f31e722da9b636c7b4f7defc1a736dd1bb37673edddbcb797bebf97e3df⟩
]
def nb6 : Array Node := #[
⟨78,5,[w 554,w 30,w 11,w 10,w 14,w 15],hints 0x189b6a7aec4db53746e8f6589b10626dd1b53776eef6189b11626dddba3776ef071c8b6a6d8db19db1362ac55cdb746ecdd9cfb776f2de5ebb6a7aeda9ed3138e8dd18cb19838ddd8f31e7bf509efafe⟩,
⟨78,4,[w 651,w 30,w 11,w 10,w 15],hints 0x632dd1ba31963cdddbbb1e632c798f41c722da9b636c67cc658db1b682c7990320626da9ed313632c4d8cb7463cc4d8f377626ced8ab15⟩,
⟨78,5,[w 30,w 613,w 11,w 10,w 14,w 15],hints 0x189bda7b4c4d8cbd77b2c6589b19632f758f3d77b0c7989b1e63cf718cb1e63d071b536a182c4d61b136e8c65bbb1e7aef7defc16676c4d8ab1567cc658db1b682c79903207bec017e3df⟩,
⟨78,5,[w 460,w 30,w 11,w 10,w 14,w 15],hints 0x189b6a7b4c4d8cb686d4c6589b19632f758f3696d4c7989b1e63cf718cb1e63d071c8b6a6d8db19db1362ac559f319636c6da0b1e640c81ebb6a7b4c4ded3138e8c65ba319838c79bbb1e7bf539efb00⟩,
⟨78,5,[w 30,w 149,w 153,w 10,w 14,w 15],hints 0x7aeda9ee36a6d4f5db53d98def71eebdd82ada9ec36a626c4e0e474577071b53776eef5dbbbdc586ddd8cb1963cc795db77722da9b636c7b8f7defc717bf1d160bdf7bf0724c3df73edddbcb79⟩,
⟨78,5,[w 30,w 149,w 141,w 10,w 14,w 15],hints 0x626f69ed3138daf61ecbd9626f6989bdd6d4daa0c3137b8c4e0e4745770718f3d858cc7989b1e63cf698cb1e63cddd5db1e7b0f7defc6e676c4d8ab157bf1d160bdf7bf0724c3df682c7990320⟩,
⟨78,5,[w 30,w 149,w 11,w 154,w 14,w 15],hints 0x7aeda9eeb6a8dada9ecb6a626c4db53d76d4f620dbdd7b8f760e474583071b53746e8f5dba3dd586dd18cb19582dd18f31e722da9b636c7baf7defc1a7bf1d24b3df7bf0715f3df736dd1bb376⟩,
⟨78,5,[w 30,w 149,w 11,w 145,w 14,w 15],hints 0x626f69ed3136d4daa37b137bac4e0bbd97b0f6589bda626f720e4745830718cbd958cc6589b19632f698cb74582c658f31e7b2f7defc16676c4d8ab157bf1d24b3df7bf0715f3df67cc658db1b⟩,
⟨78,6,[w 30,w 149,w 11,w 10,w 14,w 15],hints 0x3137aec4ded36a6d4f69ebbda626da989abe6d4daa3a3d77af1d1b536a18ef5decabe626c4e3a3da7b51d189b1318cf69eeac16d4daa0e3d77af071b536a18af5dec2c1626c4e0e3da7b507189b13188f69ee41c5830715dc748e8aed5f2be186da9b52c67aef5d6336a6d4309ebbd7180c4d89ac37b4f6961b136262fded3da57cb058cafc8e8c655dabb63cbf20e31e57ce45c8bdf6d4da9efb916d9265b536c576ced9dbdf626c4defb3b62b25d89b157bf259efc968e91d15dabe582f7e3a3df7bf261efc988390715f2be57cf7e0e3df7bebf1efac557cb155f2fc5f8f7d5f3df⟩,
⟨78,5,[w 509,w 30,w 11,w 10,w 14,w 15],hints 0x1ebb6a7b4da98cbd76d4c6588319632f69b53776eef61bbbda7b8ddd8cb17633071c8b6a6d8db1ed3df7bf0699f319636c6dcfb776f2de5b53d76d4f5e37bda626c4dba3196ef0718f31e9ecf7d7e3df⟩,
⟨78,4,[w 383,w 30,w 11,w 14,w 15],hints 0x626da9ed31363cdddbbb1e626c798f377722da9b636c676c4d8ab15682c7990320632dd1ba319626c658cb7463cc658f41c632cf98db1b⟩,
⟨78,5,[w 30,w 652,w 11,w 10,w 14,w 15],hints 0x189b6a7b4c4d8cb746e8c6589b19632dd18f3776eec7989b1e63cddd8cb1e63d1d20ab6a830c4c65319576c660e31e722da9b636c676c4d8ab1567cc658db1b682c79903207bebf97fbdf⟩,
⟨78,5,[w 508,w 30,w 11,w 10,w 14,w 15],hints 0x189bda7b4c4d8cb746e8c6589b19632dd18f3776eec7989b1e63cddd8cb1e63d1d213bdf7bf0599db1362ac559f319636c6da0b1e640c81b536a7b4c4ded3136e8c65ba3196eec79bbb1e7bf52defd57⟩,
⟨78,4,[w 30,w 153,w 141,w 10,w 53],hints 0x632f69eeb196eef69ee3776fac65bbb1963cf69ec31e64ac958f37463cddd61b1e7c0f81efc7167cc658db1b73edddbcb79682c7990320⟩,
⟨78,5,[w 30,w 153,w 141,w 10,w 14,w 15],hints 0x7aef69ed0cd632dd1ba3196e8c658cb746d4dddbbbda7b8dddba3196eec658f3d77b0c7989b1e632c798f37463cddd61b1e7aef7defc6e7b4f7defc7167cc658db1b73edddbcb79682c7990320⟩,
⟨78,5,[w 30,w 153,w 11,w 10,w 53,w 15],hints 0x7aeda98cb746e8c658cbda7bac65b7b776ee335bbbda7b8ddd8cb776331d189b6a58cc4d89bda582c4d8cb13632dd18f31e722da9b636c7b4f7defc7167cc658db1b73edddbcb79676c4d8ab15⟩,
⟨78,6,[w 30,w 153,w 11,w 10,w 14,w 15],hints 0x2cc7aef5ded36a6d4f69ebbda19eda9b53196d4c65ba3d76e8dd1b5374632f5d8cb748dedd18cbda632c6637b196e8f69ba2c16d4da9bbbd76eedddb537719cf5debb77582ddd61bda7b4b0560bdc582c658cb778e8dddbbb196323123a4741990560aac66d4da96341582a32db536a582b0589afc7b4c4c64b19632aedba374576c658c8bf6e8dd160ac363cbf1bbb1e582e45c8bdf6d4da9efb916d9285b536c582f69ed3df8def7defbda7bf27e37c717becf99f49d632c6560b3e636f7d8cb1b7bee7dcfca06eeddd60b9f6f2f7dbbb797bebfdefac35fcbf960aff5fef7d7f3df⟩,
⟨78,5,[w 615,w 30,w 11,w 10,w 14,w 15],hints 0x189bda7b4c4db43746e8f5d89bda626dd18f3d77b0c7989b1e63cf71ba31e63d071ebbdf7bf0599db1362ac55cdb746ecdd9a0b1e640c8236bd76d4da989bda626f698cb1963d0718f3779f4f7d7e3df⟩,
⟨78,5,[w 628,w 30,w 11,w 10,w 14,w 15],hints 0x1ebb6a7aeda98cb746e8c65ba319632dd18f3776eec79bbb1e63cddd8cb1e63d1d1c8b6a6d8db2143df7bf0699f319636c6da0b1e640c81ebb6a7aeda989b13632dd18cb7463cddd8f3777bf4f9efafe⟩,
⟨78,5,[w 30,w 141,w 11,w 10,w 53,w 14],hints 0x7b4c4d89b19632dd18cbd77b2c6589b1e63c3358f3d77b0c798cb1e63d1d1b5313586c4db53d7582da9ba3196e8c65bbb1e676c4d8ab157aef7defc6e67cc658db1b682c7990320722da9b636c⟩,
⟨78,6,[w 30,w 141,w 11,w 10,w 14,w 15],hints 0x3137aec4ded2d67b4f69ebbda62634d89b198dac65ba3d76e8dd236b74632f5d8cb74626c4d8cbda632c6589b196e8f69ba31e582c79633d77aeb0560bd8582c4d89b1e7b4c798f31363c339ed3da582c658cb1e8e8c798f31963c3163a474582b05b52fc7aeda869418830b0d89b135870620c0cb626c4c68b746e8aed8cb19576dd1ba0c2632c6560ac66eebf18f31e582f5debbdf8daf7defbd77bf2de36c6e582ced9dbdf626c4defb3b62b2d589b157becf99f4b3632c6560b3e636f7d8cb1b7bed05a0cb663cc7960b41640f7d8f3207bebfdefac6600c0160aff5fef7d803df⟩,
⟨78,5,[w 545,w 30,w 11,w 10,w 14,w 15],hints 0x1ebb6a7b4da9b53746e8f65ba3da7badd18f3d76d4c7988b1e63cf698bb1e63d1d1c8b6a6d8db1ed3df7bf069cdb746ecdd9a0b1e640c81b53d76d4f5e0c3da626c4dba474632c65bbb1e9eaf7e783df⟩,
⟨78,4,[w 479,w 30,w 10,w 14,w 15],hints 0x626da9ed313632dd1ba319626c658cb74722da9b636c676c4d8ab1567cc658db1b63cdddbbb1e626c798f377632c798f41c63cd0590320⟩,
⟨78,5,[w 30,w 11,w 582,w 10,w 14,w 15],hints 0x189b6a7b4c4d8cb746e8c6589b19632dd236b6a8dec4e3a31963cdddbbb1e626c798f377632c798f41c63c35960b1e722da9b636c676c4d8ab1567cc658db1b7bebf97e3df682c7990320⟩,
⟨78,5,[w 507,w 30,w 11,w 10,w 14,w 15],hints 0x189bda7b4c4d8cb746e8c6589b19632dd18f3776eec7989b1e63cddd8cb1e63d0723f3df7bf1b99db1362ac559f319636c6da0b1e640c81b536a7b4c4ded3136e8c65ba3196eec79bbb1e7bf539efd57⟩,
⟨78,4,[w 30,w 11,w 154,w 145,w 53],hints 0x6e8f69eeb74632f69ecb19632dd161b1963cf69ee31e63cdf5bbb1e64ac958f3777c0f81efc1a736dd1bb37667cc658db1b682c7990320⟩,
⟨78,5,[w 30,w 11,w 154,w 145,w 14,w 15],hints 0x7aef69ed0d96d4dd1ba3da7badd18cbd77b2c6589b19632dd161b1963cdddbbb1e6eec798f37763cdddbbb1e632c798f3777aef7defc167b4f7defc1a736dd1bb37667cc658db1b682c7990320⟩,
⟨78,5,[w 30,w 11,w 154,w 10,w 53,w 15],hints 0x7aeda9b73746e8365ba3da7badd189b6a58cc4d89bda576c4d8cb1963cdddbbb1e63cf69ee31e6e8c798f41c626c798f377722da9b636c7b4f7defc1a736dd1bb376676c4d8ab15682c7990320⟩,
⟨78,6,[w 30,w 11,w 154,w 10,w 14,w 15],hints 0x2cc7aef5ded36a6d4f69ebbda1b6da9b52be6d4da9ba3d76e8dd1b53741b4f5debb74576dd161bda7b4af95dbdd1b11b636ac66d4da96346d8da35db536a576aed89afc7b4c4d5f2c3632bf1ba31963cda98f3777aedddbbb6a6eec79ebb1e6ef061bbb1e7b4c798f41863cddded377838dd1ba31e57cc798f37463d0706341c6eeb05bbb1e1aac798f2c163cddc5fb7757ce45c8bdf6d4da9efb916d92a9b536c576f69ed3df830f7defbda7bf2a20c41a7bee6dcdca66e8dd15db9b6ecf7dba3767bebf1efabb5fcbf95f2fc5f8f7d7f3df7bed05a0ca963cc795f341640f7d8f320⟩,
⟨78,5,[w 483,w 30,w 11,w 10,w 14,w 15],hints 0x189bda7b4c4d8cbd77b2c6589b19632f75b4b776eef5d89bda626ddd8cb776331d1ebbdf7bf0599db1362ac559f319636c6dcfb776f2de60abd76d4da989bda626f698cc74632dd18f31e9f2f7e783df⟩,
⟨78,5,[w 640,w 30,w 11,w 10,w 14,w 15],hints 0x1ebb6a7aeda98cb746e8c65ba319632dd18f3776eec79bbb1e63cddd8cb1e63d071c8b6a6d8db2403df7bf1c59f319636c6da0b1e640c81ebb6a7aeda989b13632dd18cb7463cddd8f3777bf509efafe⟩,
⟨78,5,[w 30,w 11,w 145,w 10,w 53,w 14],hints 0x7b4c4d89b196323658cbd77b2c65b5313586c4db53d7576da9ba319626c798f37763cf5dec31e632c798f41c63cdddbbb1e676c4d8ab157aef7defc1667cc658db1b722da9b636c682c7990320⟩
]
def nb7 : Array Node := #[
⟨78,6,[w 30,w 11,w 145,w 10,w 14,w 15],hints 0x3137aec4ded2d67b4f69ebbda62637d89b19576c65633d77aeaf95dbd957cc4d89b197b4c658cb13632369ed3da576aedb52fc7aeda86f46f8deb0d89b135871be378d7626c4d5f2c66e8bf18cb1963d0558f3777aedddbbc156eec79ebb1e6eec4d89b1e7b4c798f31363cddded377838c658cb1e57cc798f31963d07063c1c63cb058f3771badddbbac16eec786131e57cf5debbdf82af7defbd77bf2fa0ac16576ced9dbdf626c4defb3b62b2f189b157becf99f4ba632c655db3e636f7d8cb1b7bebf1efac7600c015f2fc5f8f7d803df7bed05a0cbd63cc795f341640f7d8f320⟩,
⟨78,5,[w 72,w 11,w 10,w 53,w 14,w 15],hints 0x3156d8b31ebb6c7b4c558db766ecc6d8ab1b636dd98dc748e8c6d903796f2c818ab20640de59041c838c818db206410716636c5acc557f3df7bec6e3a31b7bec820e320⟩,
⟨78,5,[w 267,w 30,w 11,w 10,w 14,w 15],hints 0x189b6a7b4c4d8cb746e8c6589b19632dd1b53d76d4f5d89bda626f698cc74633071c8b6a6d8db19db1362ac559f319636c6defc1c15ef7db53d76d4f5d89bda626f698cc746331d18f31e9eaf7d7fbdf⟩,
⟨78,5,[w 275,w 30,w 11,w 10,w 14,w 15],hints 0x189b6a7b4c4db53d76d4f5d89bda626f698f3776eec7989b1e63cdde0e31e63d071c8b6a6d8db19db1362ac55efc74172f7da0b1e640c81b53d76d4f5d89bda626f698cb1963d0718f41c9ecf7d7e3df⟩,
⟨78,6,[w 30,w 11,w 10,w 53,w 14,w 15],hints 0x313586c4d6336a6d4b1961acc586b0debafc6d4da9632c67b4bf189b13632da98cb745acdd1ba36a6e8c646fb196e8c4d89b19598c658cb13632dd06db74632aed8cc741c71d23a2bb8e8c646bb1963cda98f3775acdddbbb6a6eec7869b1e6eec4d89b1e598c798f31363cddc67b7763cb058f41c1c50720e2c1838c7865b1e838c658cb1e8e8c798f31963d0723a41c5ace45c8bdf6d4da9efb916d932db536c598ced9dbdf626c4defb3b62b32589b151c2aed5dbdf5fcf7defabe7bf3257f2fe7becf99f4c7632c645d33e636f7d8cb1b7bed05a0cca63cc7858341640f7d8f320⟩,
⟨78,7,[w 30,w 11,w 10,w 14,w 15],hints 0x598c4debb135acf69b536a598f69ebbda1c8c4db531357cc65b53195acdd1ebb7457cdd1b53741c0c65ebb1957cdd189b13598c65ed31957cc6589b191b8dd1ed374582c79b531e5acdddebb77582dddb53771a8c79ebb1e582ddd89b13598c79ed31e582c7989b1e1a0ddded3775830718cb1957cc7a3a31e57cc798cb1e1910723a41c57c2f5c8b91598f7db536a600f7dc8b6c600c01b536c57c2f19db3b598f7d89b135fcf7d9db155fcbf989b155f8f7d9f33e5f8bf18cb1957c2ed9f31b57cf7d8cb1b5fef7da0b415febfd8f31e57c2c5a0b20582f7d8f320⟩,
⟨79,4,[w 64,w 279,w 27,w 20,w 21],hints 0x676e463233b67ae69cd33d676cf59eb9a7d4e45f833b7f6cf55cb3d686e85d0b43676d0da1ba167ad0da1c66686fed7e343⟩,
⟨79,4,[w 259,w 64,w 27,w 20,w 21],hints 0x19dbfd7d4ced9eb9a734cf59db3d67ae69a1ba1742d0d9db43686e859eb43687199c8b918c8cedfdb3b734cf5cd33d742d0dd0b43⟩,
⟨79,4,[w 64,w 119,w 27,w 51,w 21],hints 0x1f539167ae69cd33d67b19a3333d676e45fdb3b676fedfdb3b67aced9eb9a686e85d0b4368719162b4367ad0da1c66682d0da1ba1⟩,
⟨79,5,[w 64,w 119,w 27,w 20,w 21],hints 0x1693ea7d5191c8b918c8fa9f50e8722e459eb9167ae69f539a734e45cd33d7d4cf5cd464734cf55cb3d67b1919eb9a572e6873bea7d4fedc8b917f6fa9fd8e6722e469e2b9676fee3233b7f6cf59eab9734e695cb3d67afedcd39a686e45a1ba17d4e85d0b91742d0df5343742b15d0b438c8d0da1ac5686e86323a1572cf59eb438ccd0da1b3d686ae633466742bf1a0b437f6d0da1afc686e85fdba1⟩,
⟨79,4,[w 258,w 64,w 27,w 20,w 21],hints 0x1feb917e0e459eb9a734cf5cd33d67ae69a1ba1742d0dd0b43686e859eb4368719a303917f6e459db3b67ae699eb9a686e85a1ba1⟩,
⟨79,4,[w 64,w 114,w 27,w 51,w 20],hints 0x1f833b676cf59eb9a67b19a3333d722cedfdb3b722fedfdb91734cf5cd33d676d0da1ba168718162b4367ad0da1c66686e85d0b43⟩,
⟨79,5,[w 64,w 114,w 27,w 20,w 21],hints 0x19dc60676fc1683f07e1181f833b1d6ced9ec6067ae695cb9a735181cd33d572cf5cd33b676cf5f833d67aced9eb9a7e0e6aa4ab9722fee303911d4fc1f83fb676cedfdbf07f63999db3b7f6e69cd2b967acf55cb9a734fed9eb3d686b15a1ba18c0e85d0ac5742d0e30343742ced9db437e0d0da1b3b686e85f83a1572cf59eb438ccd0da1b3d686ae633466686bf1a1ba17f6e85d0afc742d0dfdb43⟩,
⟨79,4,[w 506,w 31,w 27,w 20,w 21],hints 0x19db917e0ced9eb9a734cf59db3d67ae69c8bfb7231819dbfb6771919ec6667afeda1ba1742d0d9db43686e859eb43687199a0b43⟩,
⟨79,5,[w 64,w 31,w 27,w 51,w 20,w 21],hints 0x33b722b41f53917e0ced9eb9a734cf59db3d67ae699ec668cccf5c8bfb7223ad9dbfb6763a15cbfb7f63999ec6667afeda1ba1742d0d9db43686e85a18ed58ad0d9eb43687199a0b43⟩,
⟨79,6,[w 64,w 31,w 27,w 20,w 21],hints 0x5a4cedf533b5a0fc1c8b915a0fc1f53f01dccedc8b3b572cf5c8b3d572e69f539a572e69c8b9a572cf5f533d572e699db3b572cf5f833d572cf59db3d572e69f839a572ae5c8b91572fee2fbfb572fedc8b915723b22fc60572ae59db3b572fee31bfb572fed9db3b5723a631c64572fed9eb3d572ae633466572ae59eb3d572fee333fb58ad0dc8b4358ae85f53a158ae85c8ba158ad0df534358ae859db3b58ad0df834358ad0d9db4358ae85f83a1572ae59eb3d572d0e33343572d0d9eb43572ae6334665f8bf17e3415f8d0dfdb43⟩,
⟨79,4,[w 63,w 31,w 345,w 20,w 21],hints 0x676e45fc33b8bae4630b3b682e7dcfb41676d05a0b9f6831995cb41686e85d0b43676d0da1ba16871997e343682d0da1bfb⟩,
⟨79,4,[w 270,w 63,w 31,w 20,w 21],hints 0x19dbf87f0ceda0b9f73ed059db41682e7da1ba1742d0d9db43686e85a0b43686fedc8b917f0cedfc33b73ed05cfb41742d0dd0b43⟩,
⟨79,4,[w 63,w 31,w 135,w 51,w 21],hints 0x1f6391676e463333b676fe23333b682e7dcfb41682fedfdb41676d05a0b9f686e85d0b43686fe15f34367ad0da1ba1682d0da1bfb⟩,
⟨79,5,[w 63,w 31,w 135,w 20,w 21],hints 0x1693ec7d8fe1c8b917f0fb1fc0f2722e4478c5d8bb199c8b918cd175f78f0722e46a12b9677199fc33b682e45a0b9f8bae7dcfb9173ed062eb4173efe1cfb41572d05a0bf8682e7d5cb9f73eae5cfb418ccd05a0ab9682e7e3339f686e45a1ba17d8e85d0b91742d0df6343742af9d0b437f0d0da1abe686e85fc3a1742bf19eb438ccd0da1afc686e86333a1572d05a0b437f6d0da1b41686ae5fdbfb⟩,
⟨79,4,[w 268,w 63,w 31,w 20,w 21],hints 0x1f7b917dee45a0b9f73ed05cfb41682e7da1ba1742d0dd0b43686e85a0b43686fedf7b917dee459db3b682e7da0b9f686e85a1ba1⟩,
⟨79,4,[w 63,w 31,w 138,w 51,w 20],hints 0x1f9b3b722cee3333b722fbe33391676d05a0b9f682fedfdb41682e7dcfb41676d0da1ba1686fbd5f343686e85d0b43682d0da1bfb⟩,
⟨79,5,[w 63,w 31,w 138,w 20,w 21],hints 0x19dbef676fcd683f37e6fbdf9b3b1eaceea72b9723199f7b911e918630c66676cee334617f03c19db3b682fbda0b9f572e7dcfbef73ed055cb4173eced9db418c2d05a0b3b682e7e30b9f682ae5a0b9f8cce7dcfab973ed0633341686af9a1ba17dee85d0abe742d0df7b43742ced9db437e6d0da1b3b686e85f9ba1686bf1a1ba18cce85d0afc742d0e33343572d05a0b437f6d0da1b41686ae5fdbfb⟩,
⟨79,4,[w 459,w 31,w 27,w 20,w 21],hints 0x19db917e6cedc8bec722fbd9dbf3676fe1a0b9f73ed059db41682e7dfdb41682feda1ba1742d0d9db43686e859eb43682d0da1bfb⟩,
⟨79,5,[w 63,w 31,w 27,w 51,w 20,w 21],hints 0x33b722b41f63917e6cedc8c667223d59dc666763c95cc668cc3c1a0b9f73ed059db41682e7da0bfb7f6d05fdb41682feda1ba1742d0d9db43686e85a18f757cd0d9eb43682d0da1bfb⟩,
⟨79,6,[w 63,w 31,w 27,w 20,w 21],hints 0x5a4cedf633b5a0fcdc8b915a0fcdf63f31f0cedc8b3b572ae5c8b91573199f63ec573199c8b915723d9f63ef572ae59db3b573199f9bf35731999db3b5723cdf9bf8572d05c8b41572e7e2eb9f572e7dc8b9f572d062eb41572e7d9db3b572d0630b41572d059db41572e7e30b9f572fed5cbfb572d0633341572d055cb41572fee333fb57cd0dc8b4357ce85f63a157ce85c8ba157cd0df634357ce859db3b57cd0df9b4357cd0d9db4357ce85f9ba15f8bf17e33d5f8d0e33343572ae5a0b41572d0dfdb43572d0da0b43572ae5fdbfb⟩,
⟨79,4,[w 448,w 34,w 31,w 20,w 21],hints 0x676e45f833b682e7dcfb41676d05a0b9f686e85d0b43676d0da1ba1682d0da1bfb67ae69cd33d676cf59eb9a682cf5a0bf9686cf5a1c66⟩,
⟨79,5,[w 34,w 279,w 31,w 27,w 20,w 21],hints 0x19db918c2ced9eb9a734cf59db3d67ae69a0b9f73ed059db41682e7d9eb41683195f53917e0cec7d33d572cf5fcb41686e85d0b43676d0da1ba167ad0da1c66682d0da18e6686bb97e343⟩,
⟨79,5,[w 259,w 34,w 31,w 27,w 20,w 21],hints 0x19dbe97d4ced9eb9a734cf59db3d67ae69a0b9f73ed059db41682e7d9eb41683195a1ba1742d0d9db43686e859eb43687199a0b4368639dc8b918c2cedf833b734cf5cd33d73ed05cfb41742d0dd0b43⟩,
⟨79,4,[w 34,w 119,w 114,w 27,w 51],hints 0x67b19e32b3d73efaa3239f734cf5cfb3d682fc23034167ad05a0b9a682e7f47b4168718631b4367ad0da1c66686e85d0b43682d0da1ba1⟩,
⟨79,5,[w 34,w 119,w 114,w 27,w 20,w 21],hints 0x8bb186308fd67ae69cd33d734cf59eb9a722e7dcfc618c8e7dcd33d73ecf5a0c5d8c0d059db4167ad05a0b9a682e7ec9b41686e85d0b43742d0da1ba167ad0da1c66686e85d0b43682d0da1ba1⟩,
⟨79,5,[w 34,w 119,w 31,w 27,w 51,w 21],hints 0x7d4e459eb9a734cf59ec658cacf5cb39f73e3f5cfc618c8e7d9eb9f67b1959db915a0ced9dbf0b5eced9eb3b67ae69a0b41686e85d0b4368718631b4367ad0da1c6673ed0da18e8676d0da1ba1⟩
]
def nb8 : Array Node := #[
⟨79,6,[w 34,w 119,w 31,w 27,w 20,w 21],hints 0x2d27d4faa30b91723185f53ea1fee45c8b3d722cf5cd3ea734e69c8b9a67afa99eb9a8c2e699eab967acf630b3d734ae5cd2b9722e45cfc5d73ee7dc8b9f1fd1762eb9f572e7d694618c2ae55cc64572cf59eb9f8cae7dcfb3d67aae632c651f8fa9f52d0722e45683ea7d43edc8b91a78ae59dafc8c2ced5cb3d67aae5cd39a572cf59eab9734e6a87ad2682bf1cfb41686e45a1ba17d4e85d0b91742d0df5343743201d0b438c2d0da1c80686e8630ba193acf59eb438cad0da1b3d686ae632c6693ae7dcfb4393ad0da1b9f686ae64e8e9742bf1d0b4393ad0da1afc686e864eba1⟩,
⟨79,5,[w 258,w 34,w 31,w 27,w 20,w 21],hints 0x1f4b917e0e459eb9a734cf5cd33d67ae69a0b9f73ed05cfb41682e7d9eb41683195a1ba1742d0dd0b43686e859eb43687199a0b436863aa2eb917d4e459db3b67ae699eb9a682e7da0b9f686e85a1ba1⟩,
⟨79,5,[w 34,w 114,w 31,w 27,w 51,w 20],hints 0x7e0ced9db3d67ae699ec658cacf59db416823f5a0c5d8c0d059eb41683195c8b3b5a4cedc8beab8ce45cd33d734cf5cfb41676d0da1ba16871762fb4367ad0da1c66682d0da18eb686e85d0b43⟩,
⟨79,6,[w 34,w 114,w 31,w 27,w 20,w 21],hints 0x33b8bacedf82d07e0fc22ebf06764099db3d8bacf5cd2b9734e6a2eb9a67aae59eb9a676ced9ebf067acf59db3d734fc1cd341572d056845d8baae55cc60572ced9db418c2d05a0b3b6823fa30c61572cf59eb418cad05a0b3d682ae632c65a92ae5c8afc8bae4480bf07e0b499db3b5a4fc1f80fb676ced5cb9a734ae59eb3d572e69cd2b967acf68cad073ebf1a0b416871f9a1ba18bae85d0c7e742d0e2eb43742ced9db437e0d0da1b3b686e85f83a1966cf59eb438cad0da1b3d686ae632c66966d05a0b43966d0da1b41686ae6598ec686bf1a1ba1966e85d0afc742d0e59b43⟩,
⟨79,4,[w 661,w 34,w 27,w 20,w 21],hints 0x676e45f833b67ae69cd33d676cf59eb9a686e85d0b43676d0da1ba167ad0da1c66682e7dcfb41676d05a0b9f67ad05a0bf9686d05a1bfb⟩,
⟨79,5,[w 34,w 31,w 345,w 27,w 20,w 21],hints 0x19db917e0ced9eb9a734cf59db3d67ae6a2eb918c2cee32b3d682e7dcfb41676d05a0b9f67ad05a0bf96824115cb41686e85d0b43676d0da1ba167ad0da18f0686bb97e343682d0da1bfb⟩,
⟨79,5,[w 270,w 34,w 31,w 27,w 20,w 21],hints 0x19dbf07e0ced9eb9a734cf59db3d67ae69a0b9f73ed059db41682e7d9eb41682fe5a1ba1742d0d9db43686e859eb436863c5a0b43686fedc8b917e0cedf833b734cf5cd33d73ed05cfb41742d0dd0b43⟩,
⟨79,4,[w 34,w 31,w 135,w 138,w 51],hints 0x734fc1fc39a67afc1f7b3d67ae6b49b3d682ff5fcb41682e7dcfb4167ad05a0b9f686fc1f9b43686e85d0b4367ad0da1ba1682d0da1bfb⟩,
⟨79,5,[w 34,w 31,w 135,w 138,w 20,w 21],hints 0x7d4fc1f8107722e69cd3f07f0e699ebea7decf59db3d67ae6aceb3d682e7dcfb4173ed05a0b9f682e7dcfb4167ad05a0b9f686e85d0b43742d0da1ba1686e85d0b4367ad0da1ba1682d0da1bfb⟩,
⟨79,5,[w 34,w 31,w 135,w 27,w 51,w 21],hints 0x7d4e45c9b9a73441dcd3f07f0e699db915a0ced9dbf0b66ced9eb3d682e7dcfb41682fe5fcb41734d05a0bf9676d05a0b9f686e85d0b43686fc1f9b43734d0da18f2676d0da1ba1682d0da1bfb⟩,
⟨79,6,[w 34,w 31,w 135,w 27,w 20,w 21],hints 0x2d27d4fa9f8391722fc1f53f0212e45c8ab9722e45cd3ea734e69c8b9a210fa9f539a572e69693f07e0ae55cbf820d1762ead0722e456845d8ba415c8b91a84ae59dafc7e0cee89ad267abf1cd33d682e45a0b9f8bae7dcfb9173ed062eb4173efc1cfb41572d05a0bf0682e7d5cb9f7f2e69cd341572d05a0b9a682fe55cbf973eae5cfb41572d05a0ab9682e7d5cb9f686e45a1ba17d4e85d0b91742d0df5343743061d0b437e0d0da1c18686e85f83a194ce69cd34394cd0da1b9a686ae6530f3742bf1d0b4394cd0da1afc686e86533a194cd05a0b437f2d0da1b41686ae5fcbfb⟩,
⟨79,5,[w 268,w 34,w 31,w 27,w 20,w 21],hints 0x1f53917d4e459eb9a734cf5cd33d67ae69a0b9f73ed05cfb41682e7d9eb41682fe5a1ba1742d0dd0b43686e859eb436863d1a0b43686fedf53917d4e459db3b67ae699eb9a682e7da0b9f686e85a1ba1⟩,
⟨79,5,[w 34,w 31,w 138,w 27,w 51,w 20],hints 0x7e0ced9db3d67a41d9ebea7decf5c8b3b5a4cedc8beab94e45cd33d676d05a0b9f682fe5fcb4167ad05a0bf9682e7dcfb41676d0da1ba1686fa9f634367ad0da18f5686e85d0b43682d0da1bfb⟩,
⟨79,6,[w 34,w 31,w 138,w 27,w 20,w 21],hints 0x33b7d4cedf82d07e0fc1f53f06764319db3d572cf5683ea7d4ae55cbef572ced9db3d7e0cf59eb3b67a421f83f0a9cae5c8afc7d4e4485c618c2b499db3b5a518630905676cee8ead0734bf19eb3d682fa9a0b9f572e7dcfbea73ed055cb4173eced9db418c2d05a0b3b682e7e30b9f7f2cf59eb41572d05a0b3d682fe55cbf9682ae5a0b9f572e7dcfab973ed055cb41687055a1ba17d4e85d0c15742d0df5343742ced9db437e0d0da1b3b686e85f83a1974cf59eb43974d0da1b3d686ae65d0f6686bf1a1ba1974e85d0afc742d0e5d343974d05a0b437f2d0da1b41686ae5fcbfb⟩,
⟨79,3,[w 457,w 31,w 20,w 21],hints 0x676e45fc33b682e7dcfb41676d05a0b9f686e85d0b43676d0da1ba1682d0da1bfb⟩,
⟨79,4,[w 456,w 31,w 27,w 20,w 21],hints 0x19db917e0ced9eb9a734cf59db3d67ae69a0b9f73ed059db41682e7d9eb41683199a1ba1742d0dd0b43686cec87343686cf5fdb43⟩,
⟨79,3,[w 618,w 27,w 20,w 21],hints 0x676e45f9b3b67ae69cd33d676cf59eb9a686e85d0b43676d0da1ba167ad0da1bfb⟩,
⟨79,4,[w 31,w 455,w 27,w 20,w 21],hints 0x19db917e6ced9eb9a734cf59db3d67ae69a1ba1742d0dd0b43686cee33343682e7dcfb41676d05a0b9f67ad05a0bfb686441a1b41⟩,
⟨79,5,[w 227,w 31,w 27,w 20,w 21],hints 0x676fa99dbf0722e45f83ea7e0cedc8b3b67ae459eb9a7d4e69cd391734cf5f533d734ced9db3d7e0cf59eb3b67ae69f839a682e45a0b9f8bae7dcfb9173ed062eb4173eced9db418c2d05a0b3b682e7e30b9f7f6cf59eb418ccd05a0b3d682fee333fb686e45a1ba17d4e85d0b91742d0df5343742ced9db437e0d0da1b3b686e85f83a1222cf59eb438ccd0da1b3d6863de3346621ed05a0b437f6d0da1b416863b5fdbfb⟩,
⟨79,5,[w 227,w 31,w 27,w 51,w 20,w 21],hints 0x33b722b41f53917e0ced9eb9a734cf59db3d67ae699ec668cccf5a0b9f73ed059db41682e7da0bfb7f6d059eb41682feda1ba1742d0d9db43686e857e34367ad0da1c66682d0da1bfb⟩,
⟨79,5,[w 581,w 34,w 31,w 27,w 20,w 21],hints 0x19db918c2ced9eb9a734cf59db3d67ae69c8bf97231759dbf96771859ec6567afe5a1ba1742d0d9db43686e859eb4368719a0e343686fedc8c5d722fa99dc61676fc19ec6567b195a0b41686bf1a18ed⟩,
⟨79,5,[w 644,w 34,w 31,w 27,w 20,w 21],hints 0x19db917e0cedc8bea722fa99dbf0676fc1a0b9f73ed059db41682e7dfcb41682fe5a1ba1742d0d9db43686e8641343687199a0b43686fedc8bea722fa99dbf0676fc19eb3d682fe5a0bf9686bf1a18f7⟩,
⟨79,6,[w 34,w 31,w 27,w 51,w 20,w 21],hints 0x33b5a4ced68391722b41682d0aaab49f52fc722e46932d07e0bf19db3b67ae459eb9a5a0e69cd391734cf48633d734ced9db3d5a4cf59eb3b67ae6884b9a67aae59ec6522b19632ab98cacf482b3d682e45a0b9f5a0e7dcfb9173ed048134173eced9db415a4d05a0b3b682e7c7fb9f682ae5a0bf9228fe5fcab97f2d047db417f2cf59eb418cad05a0b3d682fe632bf9686e45a1ba198ee85d0b91742d0e63b43742ced9db4398ed0da1b3b686e8663ba1686bf1a191398e44a63afc5f8d0e63b4398ecf59eb438cad0da1b3d6863e232c6698ed05a0b437f2d0da1b416863b9fcbfb⟩,
⟨79,7,[w 34,w 31,w 27,w 20,w 21],hints 0x5a4cedf533b5a0fc1c8b915a0fc1f53f022ccedc8b3b572cf5c8b3d5a0e69f539a572e69c8b9a21acf5f533d572e699db3b5a4cf5f833d572cf59db3d214e69f839a572d05c8b415a0e7e2eb9f572e7dc8b9f206d062eb41572e7d9db3b5a4d0630b41572d059db41200e7e30b9f572fe59eb3d572d0632b41572d059eb41572fe632bf95f8d0dc8b435f8e85f53a15f8e85c8ba15f8d0df53435f8e859db3b5f8d0df83435f8d0d9db435f8e85f83a15f8bf19eb3d5f8d0e32b435f8d0d9eb435f83e632c665f8bf1a0b415f8d0dfcb435f8d0da0b435f83bdfcbfb⟩,
⟨80,4,[w 8,w 429,w 12,w 16,w 13],hints 0x65ce0a29b2e664e21c433265ccc999388796e09e7b2e7aacc95eb32668e29c533465ccd19a38a664cd19a458668f555c334⟩,
⟨80,4,[w 616,w 8,w 12,w 16,w 13],hints 0x1973d6796cb999388710cc997332664e219a38a714cd197334668e2999334669161c13828a6cb9eab2e710cc9c4332714cd1c5334⟩,
⟨80,4,[w 8,w 225,w 12,w 47,w 13],hints 0x1e5b82664e21c43326651622c33265ce09eab2e65cf55eab2e664cb999388668e29c533466914d5c334664cd19a458666cd19a38a⟩,
⟨80,5,[w 8,w 225,w 12,w 16,w 13],hints 0x15fbcb79714dc13828a6f2de591a704e0999382664e21e5b88710e09c4332796cc9c4453710cc95fb3266514d993885b2e208cbcb796f55c13827aaf2dea918704e095c2b865cf5629b2e7aacc9992bd710e215eb32664f55c4388668e099a38a796e29c5382714cd1e5b34714ae1c53348a6cd19a2b8668e2a29b8a570cc9993348b0cd19a332668b662c458714ae199b347aacd19a2b8668e29eab8a⟩,
⟨80,4,[w 458,w 8,w 12,w 16,w 13],hints 0x1eb38279ee0999388710cc9c4332664e219a38a714cd1c5334668e299933466916226b827aae099732e664e2199388668e299a38a⟩,
⟨80,4,[w 8,w 233,w 12,w 47,w 16],hints 0x1e7b2e65ccc9993886651622c332704cb9eab2e704f55eab82710cc9c433265ccd19a38a6691355c334664cd19a458668e29c5334⟩,
⟨80,5,[w 8,w 233,w 12,w 16,w 13],hints 0x19744d65cf3d613cf79f135e7b2e23acb99944d664e2161388711135c43325b2cc9c432e65ccc9e7b32664cb99938879ee215c2b8704f5626b82238f3de7bd565ccb9eabcf7aa4619732e7aae21c42bd664cc95eb88710f5599332668ae19a38a89ae29c52b8714cd226b34714cb99733479ecd19a32e668e29e7b8a570cc9993348b0cd19a332668b662c458668ae19a38a7aae29c52b8714cd1eab34⟩,
⟨80,4,[w 294,w 196,w 12,w 16,w 13],hints 0x19738279ecb999388710cc997332664e21c13d5705135973d565d14d99458664f559a38a714cd197334668e299933466916199b34⟩
]
def nb9 : Array Node := #[
⟨80,5,[w 8,w 196,w 12,w 47,w 16,w 13],hints 0x32e704afde5b8279ecb999388710cc997332664e21994588b0cc9c13d5704475973d565c4695c3d57aa46199458664f559a38a714cd197334668e299a11f570cd19933466916199b34⟩,
⟨80,6,[w 8,w 196,w 12,w 16,w 13],hints 0x57ecb9e5b2e584f3dc138257ef3de5bcf240cb9c132e57acc9c1332584e21e5b8857ae21c13885b2cc9e5b3257ae219732e57ecc9e7b3257acc9973325b2e21e7b88570ae1c1382570f56263d5570f55c138257047a2644d570ae19732e570f56293d5570f559732e57046e29453570f5599332570af62c458570ae199332570f562c3d5570cd1c1334570e29e5b8a570e29c138a570cd1e5b34570e299732e570cd1e7b34570cd197334570e29e7b8a570ae199332570cd22c334570cd199334570b662c458570ae15c333570cd1eab34⟩,
⟨80,4,[w 8,w 12,w 614,w 16,w 13],hints 0x65ce0a1132e796e09e7b2e664e21c433265ccc999388664f557db32668e29c533465ccd19a38a668f555c334664cd19a424⟩,
⟨80,4,[w 484,w 8,w 12,w 16,w 13],hints 0x1973d6796cb999388710cc997332664e219a38a714cd197334668e2999334669091c1382844cb9eab2e710cc9c4332714cd1c5334⟩,
⟨80,4,[w 8,w 12,w 232,w 47,w 13],hints 0x1e5b8265ce09eab2e65cf55eab2e664e21c43326650895eb32662cc999388668e29c53346690921233465ccd19a38a664cd19a424⟩,
⟨80,5,[w 8,w 12,w 232,w 16,w 13],hints 0x15fbcb797089c1382844f2de5924704e0891bcb796f55c13827aaf2dea922704e0aa0abd65cf561132e664e0999388796e21c4382710cc9e5b32710af5c4332844cc9992bd664e2211388710bed98b327aacc9992fb664e21eab88668e099a38a796e29c5382714cd1e5b34715089c533457ecd19a422668e296038a714ae1c53347aacd19a2b8668e29eab8a848cc99933457acd19a33266909160424⟩,
⟨80,4,[w 481,w 8,w 12,w 16,w 13],hints 0x1eb38279ee0999388710cc9c4332664e219a38a714cd1c5334668e29993346690920fb827aae099732e664e2199388668e299a38a⟩,
⟨80,4,[w 8,w 12,w 234,w 47,w 16],hints 0x1e7b2e704cb9eab2e704f55eab8265ccc99938866507d5eb32664e21c433265ccd19a38a66909212334668e29c5334664cd19a424⟩,
⟨80,5,[w 8,w 12,w 234,w 16,w 13],hints 0x19741f65cf3d613cf79f07de7b2e24ecbaa6abd704f560fb8224cf3de7bd565ccb9eabcf7aa4899732e664af59938883ee21c42bd710cca0fb32710cb99733279ecc99932e664e21e7b88664bed993887aae21c42fb710cc9eab3266907d9a38a580e29c541f714cd160334714cb99733479ecd19a32e668e29e7b8a668ae19a38a7aae29c52b8714cd1eab34848cc99933457acd19a33266909160424⟩,
⟨80,4,[w 285,w 8,w 197,w 16,w 13],hints 0x19738279ecb9c13d570507d973d565d0899a38a714cd197334668e2a12334668f5599388710cc997332664e2198b32668cc99a424⟩,
⟨80,5,[w 8,w 12,w 197,w 47,w 16,w 13],hints 0x32e704afde5b8279ecb9c13d570449d973d565c4915ebd57aa48999388710cc997332664e219912957acc998b32668e29c533465ccd19a38a66909212334848cd19a3d5664cd19a424⟩,
⟨80,6,[w 8,w 12,w 197,w 16,w 13],hints 0x57ecb9e5b2e584f3dc138257ef3de5bcf254cb9c132e57aaf5c138257af560f3d557af55c138257a4a20f41f57aaf59732e57af5610bd557af559732e57a49610c2257acc9c133257ae21e5b8857ae21c138857acc9e5b3257ae219732e57acc9e7b3257acc99733257ae21e7b885f6bed7db315f6cc9eab32570cd1c1334580e29e5b8a570e29c138a580cd1e5b34570e299732e57ecd1e7b34570cd197334580e29e7b8a5710915c42457acd1eab34570cd15c33457b091eabd55710919933257acd15eb34570cd19933457b09160424⟩,
⟨80,6,[w 172,w 8,w 12,w 16,w 13],hints 0x57ed29e5b4a57ef3dc138257ef3de5bcf57ed29c134a57acc5c1331584e21e5b8857ae21c13885b2cc5e5b3157ae21a534a57ecc5e7b3157acc5a533157ee21e7b88570ccdc1333580e29e5b8a570e29c138a580ccde5b33570e29a534a57eccde7b33570ccda533357ee29e7b8a57109198b3157acce2c333570ccd98b335810922c42457eafe0f41f57ef55c138257ef560f3d557eb01c13825f6bed7db2e5f6f55a532e57ef5598b3257aaf5a6b3257aaf598b3157ef55a6b4d57ef5599b34570ae1a7b34570ae199b3357ef55a7b4f⟩,
⟨80,6,[w 169,w 8,w 12,w 16,w 13],hints 0x57ecb9e5b2e584f3dd2ba557ef3de5bcf584cb9d2b2e57acc9d2b32584e1de5b8757ae1dd2b87584cc9e5b3257ae1d9732e57ecc9e7b3257acc9973325b2e1de7b87570cd1d2b34580e25e5b89570e25d2b89580cd1e5b34570e259732e57ecd1e7b34570cd197334580e25e7b895710919933257acd22c334570cd1993345810922c4245f6bed7db825f6f55d2b82580b0a10c2257ef559732e57ef5610bd5580b019732e580f55c3b8857aaf59933257aaf5c3b87580f5599332580f55c4b8a570ae19a334570ae1c4b89580f559a334⟩,
⟨80,4,[w 473,w 26,w 8,w 12,w 16],hints 0x65acc598b8765accd99b89662ccd99c24694cb59732e69acc59933269eccd9a334702cb5e7b2d70ecc5c3b31712ccdc4b33702e95c1382⟩,
⟨80,5,[w 26,w 472,w 8,w 12,w 16,w 13],hints 0x1e5b8179ee05c0b8770ef39c3bcf7a6e1dc0b89712f35c4bcf7a4e25c3b8971309097381584e0596b2d662cc599b3374ae05c138279ef55eac2274ce1dc438874ee25c538a7aabed603d5⟩,
⟨80,5,[w 432,w 26,w 8,w 12,w 16,w 13],hints 0x196b81796cb5c0b8770ef3996b2965ae1dc0b89712f3596b2a65ae25c3b89713091d2b81704e09a532d65ccb9d3387710e21d3b89714e29e5b81796e05e7b2d8b0e1d98b31848e2599b337aab01eaafb⟩,
⟨80,4,[w 470,w 26,w 8,w 12,w 13],hints 0x662e1dc3b31666e25c4b33662ccd99c2474ae05c138269acc59933269eccd9a33465ae05e7b2d662cb598b87666cb599b8965ad299732e⟩,
⟨80,5,[w 26,w 476,w 8,w 12,w 16,w 13],hints 0x196bcf79ecb598bcb79ccc596b31662f4d99bcb79accd96b33666f4998b33667091c0b81262cb55fb2d70ecc5c4b33796f55eac1f694cb59732e69acc59933269eccd9a3347aabed603d5⟩,
⟨80,5,[w 469,w 26,w 8,w 12,w 16,w 13],hints 0x196b8179ecb598b7f702cc596b31662f4d99b80702ccd96b33666f4998b33667091d2b81704e09a532d65ccb9a6b31664cc9a7b33668cd1e5b8179ecb5e7b2d8b0cc5c3b31848ccdc4b337aab01eaafb⟩,
⟨80,5,[w 26,w 142,w 151,w 12,w 16,w 13],hints 0x796e05e9381702f2dc0bce8a4f49e9bd383ce05e6b8165acb61245857b091c0b89712f2dc4bd257ee2598b31666ccec7b8974ae05c13827a4f55eac537ab161603d57ab091603d574ee25c538a⟩,
⟨80,5,[w 26,w 142,w 143,w 12,w 16,w 13],hints 0x65af3de7b2d898f35e73ce65af3d96bd3702e0610b2d7a4cb61245857b09199bcd584ccd96b33666f3d98b33666e26c833379af55eac4d694cb59732e7ab161603d57ab091603d569eccd9a334⟩,
⟨80,5,[w 26,w 142,w 8,w 144,w 16,w 13],hints 0x796e05e9b81898e05e738165acb5c0bcb702f3611bd37a4f4e12458571091c0b8770ef2dc3bd357ee1d98b31b32e1d99b3374ae05c13827a6f55eac227ab161603d57ab0916cbd574ce1dc4388⟩,
⟨80,5,[w 26,w 142,w 8,w 155,w 16,w 13],hints 0x65af3de7b2d702e062932d7a6cb6103ce79af3996bcf65af4a1245857109198bce584cc596b31662f3d98b87b34cc599b3379cf55eac1f694cb59732e7ab161603d57ab0916cbd569acc599332⟩,
⟨80,6,[w 26,w 142,w 8,w 12,w 16,w 13],hints 0x32d796cb5e7b81702f3de5bcf65ae0596abd702e062c3cb797161c0b8126ef2de72bd65acb62c3cf79f16196b2d26cf3de9ab8702e06123cb797091c0b8126af2de6ab865acb6123cf79f09196b2d268f3de94245710915ec588b0ae15c2b8266e05c0ac2796f2d613817024c9e5bcb260cb596abf79ef3d5fb2d65a4bde7bcfa72ae198afb8b0cc685abd666bee12333580e95d2bd5702e05eaba5705255c0b82580d29a53d565acb5eab4a65d25596b2e7ab255eac958b11615ec95580f562c3d57ab255eac958490915c4955b2f56123d57ab255eac955f6bed60495580f557dbd5⟩,
⟨80,5,[w 611,w 26,w 8,w 12,w 16,w 13],hints 0x1e5b8179ee0598bcb702cc594b31662f3dc0b89712f35c4bcf7a4e2598b2f663091d2b81704e09e7bd57ab089a6b31664cc9d3b89714e29c0bcb702f2e293cf65acb5c3b3171309199b335f6f55603d5⟩,
⟨80,4,[w 667,w 26,w 8,w 16,w 13],hints 0x65ae05e7b2d666e25c4b3365accd99b8974ae05c1382694cb59732e69eccd9a334662e1dc3b3165acc598b87666cc599c24662d3599332⟩,
⟨80,5,[w 26,w 477,w 8,w 12,w 16,w 13],hints 0x196b8179ecb598b8770ecc596b31662e1d99b89712ccd96b33666e2598b336671620f381842cb49d33157acc61233374ae05c1382694cb59732e69acc59933269eccd9a3347aabed603d5⟩,
⟨80,5,[w 464,w 26,w 8,w 12,w 16,w 13],hints 0x196bcf79ecb598b8770ecc596b31662e1d99b89712ccd96b33666e2598b3366716216bd57ab07da532d65ccb9a6b31664cc9a7b33668cd1c0b8179ecb5e7b2d70ecc5c3b31712ccdc4b337aab01eaafb⟩,
⟨80,4,[w 26,w 151,w 143,w 12,w 47],hints 0x662f3de9b31712f3de938971ccc5c4b31666f3de6b33672ce599b87666e27473337acf59eac5369acc59933274ee25c538a69eccd9a334⟩,
⟨80,5,[w 26,w 151,w 143,w 12,w 16,w 13],hints 0x796f3de793d662e1dc3b3170ecc598b87702e25c4bcf7a4e25c3b31712cc599bcb79accd96b33662ccd99b87666e26c9333796f55eac4d79ef55eac5369acc59933274ee25c538a69eccd9a334⟩,
⟨80,5,[w 26,w 151,w 8,w 12,w 47,w 13],hints 0x796e0598b8770ecc598bcf7a6cc5c23897124f5c4bcf7a4e2598b8966316196b81584cb596bcfb5ccb598b2d662e1d99b3374ae05c138279ef55eac5369acc59933274ee25c538a694cb59732e⟩
]
def nb10 : Array Node := #[
⟨80,6,[w 26,w 151,w 8,w 12,w 16,w 13],hints 0x2bf796f2de7b81702f3de5bcf27ee05c0b31702cc5c3bcb70ee1dc0b87662f2d98b878a4e1d98bcf662cc62933170ef3dc3ab8702e05c4bcb712e25c0b8927cf2de5b89570e255fbcf79eae15c3d2570cc598b898b0e25c4b316624d22c45827907a0f2c2702e056141e83c4edc0b81a76ae196afb79ecb49cb31662af5c3b8757acc59892f70ee1e872bf666bedc4b33580e95d2bd5702e05eaba5705271c0b8257ef3de7bd58a4f55eabcf7ab272294537aad35a6c9c662cc56034d664f5598b327aae9dd3c9c712e255c3a7714f55c4b8a7ab271eac9c5f6bed6049c580f557dbd5⟩,
⟨80,5,[w 513,w 26,w 8,w 12,w 16,w 13],hints 0x196bcf79ecb5bfb8770ef2d96bcf65ae1d99bcb79accd96b33666f49c3b33667091e5bd57ab07da532d65ccb9d3387710e21a7b33668cd2263cb702e0596bcf65af3d98b3166709199b895f6f55603d5⟩,
⟨80,5,[w 486,w 26,w 8,w 12,w 16,w 13],hints 0x1e5b81796e0598b8770ecc5c3b31662e1d99b89712ccdc4b33666e2598b33667161d2b81704e0a173d57ab089a6b31664cc9a7b33668cd1e5b81796e0596b2d662e1d98b87666e2599b897aab01eaafb⟩,
⟨80,5,[w 26,w 143,w 8,w 12,w 47,w 16],hints 0x79ecb596b31662e1d98bcb79ccc596b336664f599bcb79accd98b33667161c0b2d57ecb5c0bcbb8ae05c3b3170ecc5c4b33694cb59732e796f55eac4d69acc59933269eccd9a33474ae05c1382⟩,
⟨80,6,[w 26,w 143,w 8,w 12,w 16,w 13],hints 0x32d796cb5e7ac279ef3de5bcf65a50d96b31898cc5c3bcb70ee1e26387662f2d98b8765acb598bcf662cc596b3170ef3dc3b33570ccd613cb796ae15c3cd570cb596b3379eccd99b2d6664f9e7bcf570cc598b338b0ccd99b316664d62c458a90ae1c0afb796e04a1421842afd96b2d57f0861093b65acb4a0b8770eaf598b3157ae1dc3932662cc68c2c2712bed99b33580f2de5bd5898f55eabcb7ab2ca2644d580d29a53d565acb5eab4a65d2c996b2e7aad35a6cb2662cc56034d664f5598b327aad3da7cb2666ccd5c34f668f5599b347ab2c9eacb25f6bed604b2580f557dbd5⟩,
⟨80,5,[w 375,w 26,w 8,w 12,w 16,w 13],hints 0x1e5b8179ee05c0b8770ef39c3bcf7a6e1d99bcb702ccd95333666f3d97b33667161d2b81704e09e7bd57ab089d3387710e21a7b33668cd1c0bcb702f2e10bcf65acb5c3c58662cc5c4b335f6f55603d5⟩,
⟨80,4,[w 398,w 26,w 12,w 16,w 13],hints 0x65ae05e7b2d662e1dc3b3165acc598b8774ae05c1382694cb59732e69acc599332666e25c4b3365accd99b89662ccd99c24666d3d9a334⟩,
⟨80,5,[w 26,w 8,w 512,w 12,w 16,w 13],hints 0x196b8179ecb598b8770ecc596b31662e1e263818a4cb62c331666e25c4b3365accd99b89662ccd99c246665195c33374ae05c1382694cb59732e69acc5993327aabed603d569eccd9a334⟩,
⟨80,5,[w 482,w 26,w 8,w 12,w 16,w 13],hints 0x196bcf79ecb598b8770ecc596b31662e1d99b89712ccd96b33666e2598b3366709234bd57ab135a532d65ccb9a6b31664cc9a7b33668cd1c0b8179ecb5e7b2d70ecc5c3b31712ccdc4b337aab01eaafb⟩,
⟨80,4,[w 26,w 8,w 144,w 155,w 47],hints 0x70ef3de9b87662f3de7331662e1f49331666f3de9333666e39c4b33672ce599b897acf59eac2274ce1dc438869acc59933269eccd9a334⟩,
⟨80,5,[w 26,w 8,w 144,w 155,w 16,w 13],hints 0x796f3de7949702e1dc3bcf7a6e1d98bcb79ccc596b31662e1ece331666e25c4b33712ccd99b89666e25c4b33662ccd99b89796f55eac1f79ef55eac2274ce1dc438869acc59933269eccd9a334⟩,
⟨80,5,[w 26,w 8,w 144,w 12,w 47,w 13],hints 0x796e05c1b8770e525c3bcf7a6e1d96b81584cb596bcfb64cb598b31666e25c4b33666f3de933370eccd99c2465accd99b8974ae05c138279ef55eac2274ce1dc4388694cb59732e69eccd9a334⟩,
⟨80,6,[w 26,w 8,w 144,w 12,w 16,w 13],hints 0x2bf796f2de7b81702f3de5bcf296e05c0abd702e05c3bcb70ee1dc0b87294f2de5b8757ae1d5fbcf79eaf55ebd3291132262c2702e056144c89851dc0b81a82af596afb79ecb6892bf662bedc3b31666e0599b89796e25c4b81712ccde5b33713085c4b3379eccd99c21666e25e7b89848e1dc3b3357accd99b876670909b424712ae1c4b3328accd99ab8666e2497b895b2e95d2bd5702e05eaba5705295c0b8257ef3de7bd5842f55eabcf7ab29610c227aae99d34a570ee1d5eba6710f55c3b887ab295eaca55f6bed6cca5580f557dbd57aad3da7ca5666ccd6cb4f668f5599b34⟩,
⟨80,5,[w 493,w 26,w 8,w 12,w 16,w 13],hints 0x196bcf79ecb598bcb79ccc596b31662f4dc0389712f2d96bcf65ae2598b89663161e5bd57ab07da532d65ccb9a6b31664cc9d3b89714e2a0f3cb702e0596bcf65af3d98c58662e1d99b335f6f55603d5⟩,
⟨80,5,[w 603,w 26,w 8,w 12,w 16,w 13],hints 0x1e5b81796e0598b8770ecc5c3b31662e1d99b89712ccdc4b33666e2598b33667091d2b81704e0a363d57ab14da6b31664cc9a7b33668cd1e5b81796e0596b2d662e1d98b87666e2599b897aab01eaafb⟩,
⟨80,5,[w 26,w 8,w 155,w 12,w 47,w 16],hints 0x79ecb596b3166252598bcb79ccc5c0b2d57ecb5c0bcbb92e05c3b3165accd99b89666f2de6b33662ccd99c24666e25c4b33694cb59732e796f55eac1f69acc59933274ae05c138269eccd9a334⟩,
⟨80,6,[w 26,w 8,w 155,w 12,w 16,w 13],hints 0x32d796cb5e7ac279ef3de5bcf65a53d96b3157acc5613cb796af55ebce57acb596b3179ecc598b2d662529e7bcfa9aaf5c0afb796e04a74528a4afd96b2d57f14a2914765acb68e2c270ebed98b3166707999b89796e25c4c1e712ccde5b33712cb596b3379eccd99b2d666e25e7b89848cc598b3357accd99b316670909bc24666ae199b8929ae25c4ab8712ccc99333584f2de5bd583cf55eabcb7ab2e60f41f5b2d29a53d565acb5eab4a65d2e596b2e7aad35a6cb9662cc55eb4d664f5598b327ab2e5eacb95f6bed6ccb9580f557dbd57aad3da7cb9666ccd6cb4f668f5599b34⟩,
⟨80,5,[w 152,w 8,w 12,w 47,w 16,w 13],hints 0x32e704afde5b8279ecb999388710cc997332664e21994588b0cc99a38a714cd197334668e299a424848cd1993346690915fb82584cb97dbd57aacca2c3327aacd212334⟩,
⟨80,5,[w 294,w 26,w 8,w 12,w 16,w 13],hints 0x196b8179ecb598b8770ecc596b31662e1dc0bcb702f2d96bcf65af3d98c58663091d2b81704e09a532d65ccb9a6b31664cc9eac2423ef55c0bcb702f2d96bcf65af3d98c5866316199b335f6f55603d5⟩,
⟨80,5,[w 285,w 26,w 8,w 12,w 16,w 13],hints 0x196b8179ecb5c0bcb702f2d96bcf65af3d99b89712ccd96b33666e2612333667091d2b81704e09a532d65ccb9eac58252f55a7b33668cd1c0bcb702f2d96bcf65af3d98b3166709199c245f6f55603d5⟩,
⟨80,6,[w 26,w 8,w 12,w 47,w 16,w 13],hints 0x32d57ecb561381702afd5fabfaa8afde5afb702e0692ac279ebed96b2d662e0598b87584e1dc3b8170ecc4a7b3170ecb596b3157ecc598b2d662e1ca5b87662af598c582a71622c2bd8b0cc4a3b31666e0599b89584e25c4b81712ccca1b33712cb596b3357eccd99b2d666e249fb89666ae199c242a5092122b8848ccc9db33848cc598b338b0ccd99b316670922c424584e95d2bd5702e05eaba5705319c0b8257ed29a53d565acb5eab4a65d31996b2e2a3319603d55f6f55eacc67ab3197dafb7aad35a6cc6662cc49534d664f5598b327aad3da7cc6666ccc9034f668f5599b34⟩,
⟨80,7,[w 26,w 8,w 12,w 16,w 13],hints 0x57ecb5e5b2d584f3dc0b8157ef3de5bcf2a8cb5c0b2d57acc5c0b31584e1de5b8757ae1dc0b872a0cc5e5b3157ae1d96b2d57ecc5e7b3157acc596b31298e1de7b87570ccdc0b33584e25e5b89570e25c0b89288ccde5b33570e2596b2d57eccde7b33570ccd96b33280e25e7b8957109198b3157acce2c333570ccd98b332710922c4245f64b5d2ba55f6f55c0b815f6f55d2b825f6bedc0b825f64b1a534a5f6f5596b2d5f6f55a532e5f6bed96b2e5f6f55a6b4d5f6bed98b315f64ada6b325f6f5598b325f6f55a7b4f5f6bed99b33570485a7b34570f5599b34⟩,
⟨81,4,[w 56,w 230,w 24,w 18,w 17],hints 0x676e462bb3b67ce6dcdb3e676cf99f39b818e4607b3b826cf95cb3e686e85d0b43676d0da1ba167cd0da1c5968704d60b43⟩,
⟨81,4,[w 252,w 56,w 24,w 18,w 17],hints 0x19dc14818ced9f39b736cf99db3e67ce6da1ba1742d0d9db43686e859f343687165c8b918aecee09b3b736cf9cdb3e742d0dd0b43⟩,
⟨81,4,[w 56,w 121,w 24,w 55,w 17],hints 0x20639167ce6dcdb3e67d1662cb3e676e4609b3b67704e09b3b67cced9f39b686e85d0b4368715d60b4367cd0da1c59680d0da1ba1⟩,
⟨81,5,[w 56,w 121,w 24,w 18,w 17],hints 0x164c0c81915dc8b918af03206158722e459f39167ce6e0639b736e45cdb3e818cf9cdc57736cf95cb3e67d15d9f39b572e6cabc0c81904dc8b9182703209956722e455cab967704e2bb3b826cf99f2b9736e6d5cb3e67d04dcdb9b686e45a1ba1818e85d0b91742d0e06343742b05d0b438aed0da1ac1686e862bba1572cf99f3438b2d0da1b3e686ae62cc59742b05a0343826d0da1ac1686e8609ba1⟩,
⟨81,4,[w 352,w 56,w 24,w 18,w 17],hints 0x20a39181ee459f39b736cf9cdb3e67ce6da1ba1742d0dd0b43686e859f34368716628b91826e459db3b67ce6d9f39b686e85a1ba1⟩,
⟨81,4,[w 56,w 128,w 24,w 55,w 18],hints 0x207b3b676cf99f39b67d1662cb3e722cee09b3b72304e09b91736cf9cdb3e676d0da1ba168714560b4367cd0da1c59686e85d0b43⟩,
⟨81,5,[w 56,w 128,w 24,w 18,w 17],hints 0x19dc5167703d67c0f81f14607b3b2b6ced9f45167ce6d5cb9b737145cdb3e572cf9cdb3b676cfa07b3e67cced9f39b81ee6d5cab972304e28b912b503e07c13676cee09c0f8265599db3b826e6dcdab967ccf95cb9b73704d9f33e686b05a1ba18a2e85d0ac1742d0e28b43742ced9db4381ed0da1b3b686e8607ba1572cf99f3438b2d0da1b3e686ae62cc59686b05a1ba1826e85d0ac1742d0e09b43⟩,
⟨81,4,[w 419,w 25,w 24,w 18,w 17],hints 0x19db9181eced9f39b736cf99db3e67ce6dc8c137231459dc1367715d9f45967d04da1ba1742d0d9db43686e859f343687165a0343⟩,
⟨81,5,[w 56,w 25,w 24,w 55,w 18,w 17],hints 0x33b722b260639181eced9f39b736cf99db3e67ce6d9f4598b2cf9c8c1372256d9dc136765615cc138265599f45967d04da1ba1742d0d9db43686e85a195d582d0d9f343687165a0343⟩,
⟨81,6,[w 56,w 25,w 24,w 18,w 17],hints 0x592cee0633b59f03dc8b9159303e0640f2bccedc8b3b572cf9c8b3e572e6e0639b572e6dc8b9b572cfa0633e572e6d9db3b572cfa07b3e572cf99db3e572e6e07b9b572ae5c8b9157304e2741357304dc8b9157257227451572ae59db3b57304e2ac1357304d9db3b5725662ac5757304d9f33e572ae62cc59572ae59f33e57304e2cc13582d0dc8b43582e86063a1582e85c8ba1582d0e06343582e859db3b582d0e07b43582d0d9db43582e8607ba1572ae59f33e572d0e2cb43572d0d9f343572ae62cc59572ae560b40572d0e09b43⟩
]
def nb11 : Array Node := #[
⟨81,4,[w 66,w 25,w 344,w 18,w 17],hints 0x676e4608b3b898e462933b680e79cf340676d01a039e6811655cb40686e85d0b43676d0da1ba16871657eb43680d0da1c13⟩,
⟨81,4,[w 354,w 66,w 25,w 18,w 17],hints 0x19dc11822ceda039e73cd019db40680e79a1ba1742d0d9db43686e85a034368704dc8b91822cee08b3b73cd01cf340742d0dd0b43⟩,
⟨81,4,[w 66,w 25,w 126,w 55,w 17],hints 0x206b91676e462cb3b6770462cb3b680e79cf34068104e09b40676d01a039e686e85d0b4368704566b4367cd0da1ba1680d0da1c13⟩,
⟨81,5,[w 66,w 25,w 126,w 18,w 17],hints 0x164c0d81b045c8b9182303608962722e44b0c4c899165c8b918b313207160722e46a1ab967716608b3b680e45a039e898e79cf39173cd022634073d045cf340572d01a0411680e795cb9e73cae5cf3408b2d01a02b9680e7a2cb9e686e45a1ba181ae85d0b91742d0e06b43742b35d0b43822d0da1ac9686e8608ba1742bf59f3438b2d0da1afd686e862cba1572d01a0343826d0da1b40686ae609c13⟩,
⟨81,4,[w 355,w 66,w 25,w 18,w 17],hints 0x20739181ce45a039e73cd01cf340680e79a1ba1742d0dd0b43686e85a034368704e0739181ce459db3b680e79a039e686e85a1ba1⟩,
⟨81,4,[w 66,w 25,w 125,w 55,w 18],hints 0x20833b722cee2cb3b72303a2cb91676d01a039e68104e09b40680e79cf340676d0da1ba168703966b43686e85d0b43680d0da1c13⟩,
⟨81,5,[w 66,w 25,w 125,w 18,w 17],hints 0x19dc0e67704167c1082103a0833b2caceea7ab9723166073912c914a29459676cee2cc528225819db3b681039a039e572e79cf40e73cd015cb4073cced9db408a4d01a033b680e7a2939e680ae5a039e8b2e79cf2b973cd022cb40686b35a1ba181ce85d0acd742d0e07343742ced9db43820d0da1b3b686e86083a1686bf5a1ba18b2e85d0afd742d0e2cb43572d01a0343826d0da1b40686ae609c13⟩,
⟨81,4,[w 454,w 25,w 24,w 18,w 17],hints 0x19db91820cedc8c0d7230399dc10677045a039e73cd019db40680e7a09b4068104da1ba1742d0d9db43686e859f343680d0da1c13⟩,
⟨81,5,[w 66,w 25,w 24,w 55,w 18,w 17],hints 0x33b722b2606b91820cedc8c597225959dc596765895cc598b2581a039e73cd019db40680e79a0413826d0209b4068104da1ba1742d0d9db43686e85a196759ad0d9f343680d0da1c13⟩,
⟨81,6,[w 66,w 25,w 24,w 18,w 17],hints 0x592cee06b3b59f041c8b9159304206c102d0cedc8b3b572ae5c8b9157316606c0d573165c8b9157259a06c0e572ae59db3b573166084105731659db3b57258e08411572d01c8b40572e7a2639e572e79c8b9e572d0226340572e799db3b572d0229340572d019db40572e7a2939e57304d5cc13572d022cb40572d015cb4057304e2cc1359ad0dc8b4359ae8606ba159ae85c8ba159ad0e06b4359ae859db3b592d0e08343592d0d9db4359ae86083a15fabf57eb3e5fad0e2cb43572ae5a0340572d0e09b43572d0da0343572ae609c13⟩,
⟨81,4,[w 561,w 25,w 24,w 18,w 17],hints 0x676e4607b3b67ce6dcdb3e676cf99f39b680e79cf340676d01a039e67cd01a0412686e85d0b43676d0da1ba167cd0da1c59680d0da1c13⟩,
⟨81,4,[w 386,w 33,w 25,w 18,w 17],hints 0x676e4607b3b680e79cf340676d01a039e686e85d0b43676d0da1ba1680d0da1c1367ce6dcdb3e676cf99f39b680cf9a0412686cf9a1c59⟩,
⟨81,5,[w 33,w 230,w 25,w 24,w 18,w 17],hints 0x19db918a4ced9f39b736cf99db3e67ce6da039e73cd019db40680e799f3406811620639181ececb5b3e572cfa09340686e85d0b43676d0da1ba167cd0da1c59680d0da19566865a97eb43⟩,
⟨81,5,[w 252,w 33,w 25,w 24,w 18,w 17],hints 0x19dc0b818ced9f39b736cf99db3e67ce6da039e73cd019db40680e799f340681161a1ba1742d0d9db43686e859f343687165a034368655dc8b918a4cee07b3b736cf9cdb3e73cd01cf340742d0dd0b43⟩,
⟨81,4,[w 33,w 121,w 128,w 24,w 55],hints 0x67d16a2c33e73d0322bb9e736cf9cf33e68103e28b4067cd01a039b680e7b4834068714a2ab4367cd0da1c59686e85d0b43680d0da1ba1⟩,
⟨81,5,[w 33,w 121,w 128,w 24,w 18,w 17],hints 0x89914a2916e67ce6dcdb3e736cf99f39b722e79cf4528aee79cdb3e73ccf9a044c8a2d019db4067cd01a039b680e7aca340686e85d0b43742d0da1ba167cd0da1c59686e85d0b43680d0da1ba1⟩,
⟨81,5,[w 33,w 121,w 25,w 24,w 55,w 17],hints 0x818e459f39b736cf99f4588b0cf9cab9e73c5b9cf4528aee799f39e67d1619db9159eced9dc0fb60ced9f33b67ce6da0340686e85d0b4368714a2ab4367cd0da1c5973cd0da1958676d0da1ba1⟩,
⟨81,6,[w 33,w 121,w 25,w 24,w 18,w 17],hints 0x2c98190322939172314a0640c2e0e45c8b3e722cf9cdc0c736e6dc8b9b67d0319f39b8a4e6d9f2b967ccfa2933e736ae5cdab9722e45cf44c73ce79c8b9e2df1322639e572e7964c528a4ae55cc57572cf99f39e8b0e79cf33e67cae62c4582db032062cf722e4567c0c8185b1c8b91a7aae59dafd8a4ced5cb3e67cae5cdb9b572cf99f2b9736e6e882c9680bf5cf340686e45a1ba1818e85d0b91742d0e063437431e9d0b438a4d0da1c7a686e86293a193ccf99f3438b0d0da1b3e686ae62c45993ce79cf34393cd0da1b9e686ae64f159742bf5d0b4393cd0da1afd686e864f3a1⟩,
⟨81,5,[w 352,w 33,w 25,w 24,w 18,w 17],hints 0x205b9181ee459f39b736cf9cdb3e67ce6da039e73cd01cf340680e799f340681161a1ba1742d0dd0b43686e859f343687165a034368656a26391818e459db3b67ce6d9f39b680e79a039e686e85a1ba1⟩,
⟨81,5,[w 33,w 128,w 25,w 24,w 55,w 18],hints 0x81eced9db3e67ce6d9f4588b0cf99db406805b9a044c8a2d019f340681161c8b3b592cedc8c0cb8ee45cdb3e736cf9cf340676d0da1ba16871322734367cd0da1c59680d0da195b686e85d0b43⟩,
⟨81,6,[w 33,w 128,w 25,w 24,w 18,w 17],hints 0x33b898cee07acf81f03e2640f6765cd9db3e898cf9cdab9736e6e2639b67cae59f39b676ced9f40f67ccf99db3e73703dcdb40572d0167c4c898ae55cc51572ced9db408a4d01a033b6805be29452572cf99f3408b0d01a033e680ae62c458a94ae5c8afd898e44b940f81eb259db3b59303e0796c676ced5cb9b736ae59f33e572e6dcdab967ccfa8d2cf73cbf5a03406871dda1ba1898e85d0c77742d0e26343742ced9db4381ed0da1b3b686e8607ba1968cf99f3438b0d0da1b3e686ae62c459968d01a0343968d0da1b40686ae65a15c686bf5a1ba1968e85d0afd742d0e5a343⟩,
⟨81,4,[w 409,w 25,w 24,w 18,w 17],hints 0x676e4607b3b67ce6dcdb3e676cf99f39b680e79cf340676d01a039e67cd01a0412686e85d0b43676d0da1ba167cd0da1c59680d0da1c13⟩,
⟨81,4,[w 430,w 33,w 24,w 18,w 17],hints 0x676e4607b3b67ce6dcdb3e676cf99f39b686e85d0b43676d0da1ba167cd0da1c59680e79cf340676d01a039e67cd01a0412686d01a1c13⟩,
⟨81,5,[w 33,w 25,w 344,w 24,w 18,w 17],hints 0x19db9181eced9f39b736cf99db3e67ce6e263918a4cee2c33e680e79cf340676d01a039e67cd01a04126805d95cb40686e85d0b43676d0da1ba167cd0da19606865d57eb43680d0da1c13⟩,
⟨81,5,[w 354,w 33,w 25,w 24,w 18,w 17],hints 0x19dc0f81eced9f39b736cf99db3e67ce6da039e73cd019db40680e799f340681049a1ba1742d0d9db43686e859f343686585a034368704dc8b9181ecee07b3b736cf9cdb3e73cd01cf340742d0dd0b43⟩,
⟨81,4,[w 33,w 25,w 126,w 125,w 55],hints 0x73703e08b9b67d03e0733e67ce6f4a33e68105209340680e79cf34067cd01a039e68703e08343686e85d0b4367cd0da1ba1680d0da1c13⟩,
⟨81,5,[w 33,w 25,w 126,w 125,w 18,w 17],hints 0x81903e07979722e6dcdc0f822e6d9f40c81ccf99db3e67ce6ecf33e680e79cf34073cd01a039e680e79cf34067cd01a039e686e85d0b43742d0da1ba1686e85d0b4367cd0da1ba1680d0da1c13⟩,
⟨81,5,[w 33,w 25,w 126,w 24,w 55,w 17],hints 0x818e45ca39b7365e5cdc0f822e6d9db9159eced9dc0fb68ced9f33e680e79cf34068104a09340736d01a0412676d01a039e686e85d0b4368703e08343736d0da1962676d0da1ba1680d0da1c13⟩,
⟨81,6,[w 33,w 25,w 126,w 24,w 18,w 17],hints 0x2c981903207b9172303e0640f2f6e45c8ab9722e45cdc0c736e6dc8b9b2f50320639b572e6d64c0f81eae55cc112f1132262cf722e4567c4c8985ddc8b91a86ae59dafd81ecee8a2c967cbf5cdb3e680e45a039e898e79cf39173cd022634073d03dcf340572d01a040f680e795cb9e824e6dcdb40572d01a039b6810495cc1273cae5cf340572d01a02b9680e795cb9e686e45a1ba1818e85d0b91742d0e063437430a1d0b4381ed0da1c28686e8607ba194ee6dcdb4394ed0da1b9b686ae653963742bf5d0b4394ed0da1afd686e8653ba194ed01a0343824d0da1b40686ae609413⟩,
⟨81,5,[w 355,w 33,w 25,w 24,w 18,w 17],hints 0x206391818e459f39b736cf9cdb3e67ce6da039e73cd01cf340680e799f340681049a1ba1742d0dd0b43686e859f343686591a034368704e06391818e459db3b67ce6d9f39b680e79a039e686e85a1ba1⟩,
⟨81,5,[w 33,w 25,w 125,w 24,w 55,w 18],hints 0x81eced9db3e67c5e59f40c81ccf9c8b3b592cedc8c0cb96e45cdb3e676d01a039e68104a0934067cd01a0412680e79cf340676d0da1ba168703206b4367cd0da1965686e85d0b43680d0da1c13⟩,
⟨81,6,[w 33,w 25,w 125,w 24,w 18,w 17],hints 0x33b818cee07acf81f03e0640f6765f99db3e572cf967c0c818ae55cc0e572ced9db3e81ecf99f33b67c5ea07c0fa9eae5c8afd818e44bec528a4b259db3b59314a29177676cee8f2cf736bf59f33e681031a039e572e79cf40c73cd015cb4073cced9db408a4d01a033b680e7a2939e824cf99f340572d01a033e6810495cc12680ae5a039e572e79cf2b973cd015cb4068709da1ba1818e85d0c27742d0e06343742ced9db4381ed0da1b3b686e8607ba1976cf99f343976d0da1b3e686ae65d966686bf5a1ba1976e85d0afd742d0e5db43976d01a0343824d0da1b40686ae609413⟩
]
def nb12 : Array Node := #[
⟨81,3,[w 595,w 25,w 18,w 17],hints 0x676e4608b3b680e79cf340676d01a039e686e85d0b43676d0da1ba1680d0da1c13⟩,
⟨81,4,[w 438,w 25,w 24,w 18,w 17],hints 0x19db9181eced9f39b736cf99db3e67ce6da039e73cd019db40680e799f340681165a1ba1742d0dd0b43686cecc0343686cfa09b43⟩,
⟨81,3,[w 412,w 24,w 18,w 17],hints 0x676e460833b67ce6dcdb3e676cf99f39b686e85d0b43676d0da1ba167cd0da1c13⟩,
⟨81,4,[w 25,w 440,w 24,w 18,w 17],hints 0x19db91820ced9f39b736cf99db3e67ce6da1ba1742d0dd0b43686cee2cb43680e79cf340676d01a039e67cd01a0413686609a1b40⟩,
⟨81,5,[w 356,w 25,w 24,w 18,w 17],hints 0x6770319dc0f722e4607c0c81ecedc8b3b67ce459f39b818e6dcdb91736cfa0633e736ced9db3e81ecf99f33b67ce6e07b9b680e45a039e898e79cf39173cd022634073cced9db408a4d01a033b680e7a2939e826cf99f3408b2d01a033e68104e2cc13686e45a1ba1818e85d0b91742d0e06343742ced9db4381ed0da1b3b686e8607ba1306cf99f3438b2d0da1b3e68659e2cc59302d01a0343826d0da1b4068657609c13⟩,
⟨81,5,[w 356,w 25,w 24,w 55,w 18,w 17],hints 0x33b722b260639181eced9f39b736cf99db3e67ce6d9f4598b2cf9a039e73cd019db40680e79a0413826d019f34068104da1ba1742d0d9db43686e857eb4367cd0da1c59680d0da1c13⟩,
⟨81,5,[w 433,w 33,w 25,w 24,w 18,w 17],hints 0x19db918a4ced9f39b736cf99db3e67ce6dc8c127231319dc126771499f45867d049a1ba1742d0d9db43686e859f34368716615b4368704dc8c4c7230319dc5267703d9f45867d161a0340686bf5a195d⟩,
⟨81,5,[w 390,w 33,w 25,w 24,w 18,w 17],hints 0x19db9181ecedc8c0c7230319dc0f67703da039e73cd019db40680e7a09340681049a1ba1742d0d9db43686e863e343687165a034368704dc8c0c7230319dc0f67703d9f33e681049a0412686bf5a1967⟩,
⟨81,6,[w 33,w 25,w 24,w 55,w 18,w 17],hints 0x33b592ced67b91722b2564ac9aacb26062fd722e4693acf81ebf59db3b67ce459f39b59ee6dcdb91736cf8bf33e736ced9db3e592cf99f33b67ce6cbdb9b67cae59f45830f1622c2b98b0cf8bbb3e680e45a039e59ee79cf39173cd00b9b4073cced9db40592d01a033b680e78b839e680ae5a041230d04a092b9824d00b6340824cf99f3408b0d01a033e68104a2c412686e45a1ba1990e85d0b91742d0e64343742ced9db43990d0da1b3b686e86643a1686bf5a1985990612642fd5fad0e64343990cf99f3438b0d0da1b3e6865a22c459990d01a0343824d0da1b4068657a09413⟩,
⟨81,7,[w 33,w 25,w 24,w 18,w 17],hints 0x592cee0633b59f03dc8b9159303e0640f310cedc8b3b572cf9c8b3e59ee6e0639b572e6dc8b9b2fecfa0633e572e6d9db3b592cfa07b3e572cf99db3e2f8e6e07b9b572d01c8b4059ee7a2639e572e79c8b9e2e8d0226340572e799db3b592d0229340572d019db402e2e7a2939e5730499f33e572d022c340572d019f34057304a2c4125fad0dc8b435fae86063a15fae85c8ba15fad0e063435fae859db3b5fad0e07b435fad0d9db435fae8607ba15fabf59f33e5fad0e2c3435fad0d9f3435fa5a62c4595fabf5a0340572d0e09343572d0da034358257e09413⟩,
⟨82,4,[w 273,w 43,w 92,w 95,w 104],hints 0x65ad5daeb2d66ad5dad33565acd59ab8b6aed91b2382694cb59732e6a0cd59b33666ed8db1b3765acdd9bb6366acdd9bb6366ed499c338⟩,
⟨82,5,[w 43,w 37,w 92,w 380,w 95,w 104],hints 0xcb5abb5d898d5e2932d66ad5dad33565acd59ab8b66ab395d33566ed8db1b3765acdd9bb6366e6295e33766acdd9bb636aed91b2382694cb59732e6c8ae9653646a0cd59b3366a4cdd9c338⟩,
⟨82,4,[w 43,w 379,w 92,w 95,w 104],hints 0x8b5169aeb5d66ae2dc5b35716cd59ab8b66ed8db1b3765acdd9bb6366acdd9bb638d2d91b244d6c914a29b646a0cd59b3366a4cdd9c338⟩,
⟨82,5,[w 43,w 37,w 92,w 95,w 104,w 378],hints 0xd5dabb2d65b1322935d574cd59aaf066ae2dc5b35716cd59ab8b578cdd9b98c66ed8db1b376c6cdd9bb6366acdd9bb63594d91b22ba8d2d91b244d6c914a29b646a0cd59b3366a4cdd9c338⟩,
⟨82,5,[w 377,w 43,w 37,w 92,w 95,w 104],hints 0x116a2935766ad5dad335716cd59ab8b66ed8db1b376c6cdd9bb6366acdd9bb636aed91b23826c914a29b646a0cd59b3366a4cdd9c338898d5d96b2d66ae2d9ab8b66ed8d9bb63574d9165364⟩,
⟨82,5,[w 579,w 43,w 37,w 92,w 95,w 104],hints 0x116a2632d66ae2dc5b3565acd59ab8b66ed8db1b3765acdd9bb6366acdd9bb638d2d91b244d694cb59732e6a0cd59b3366a4cdd9c3386aed5e2932d716cd5c5b356c6cddb1b376c8b29b22ba⟩,
⟨82,6,[w 43,w 37,w 92,w 95,w 104],hints 0x31ecb62632d31d149abb5731b14a2635d316cb5abb2d574cd5c0b35574e2dabb57574e2dc0b5a574cd5abb35574e2d96b2d574cd629335574cd596b35574e2e2938b578cddabb37578d8e26363578d8dabb63578cde26337578d8d96b2d578cde29337578cdd96b37578d8e29363574d8d9ab35574cdd5d337574cdd9ab37574d8d5e363574b29abb57574d91c0b64574d91abb64574ae9c0b82574d91a534a574ae996b2d574b29a532e574d9196b2e574d91a8350574ae99ab35574ae9a8336574d919ab36574af1a9352574d919bb37574d91a9338574ae99bb38⟩,
⟨83,4,[w 36,w 98,w 40,w 376,w 97],hints 0x6eef69ee3776bef69eeb5f6bedf5b0b616c8f7defb646c8dddbcb646bed91b23766caf69edb656cadddbc3656bed95b2b756c8d95b2be0⟩,
⟨83,5,[w 36,w 98,w 132,w 357,w 40,w 97],hints 0xd7ded3dd8def6a3a35f6eef69ee3776fad7db0b616eeadcc8b776c8f7defb646bed91b23766c8b4d683646c8dddbcb646caf69edb656bed95b2b756cab195bb656cadddbc3656c8d95b2be0⟩,
⟨83,4,[w 410,w 36,w 98,w 40,w 97],hints 0x6fb075eeb7d6c8f7defb64744d91b237d6cb0760cb6571ad95b2b7d6c8d95b2be06eef720e3776c2d85bbb7d6c8de5b23776cade1b2b77⟩,
⟨83,5,[w 36,w 98,w 132,w 40,w 97,w 656],hints 0xf69ed35f6bf1be3a3dd326dddbbab76ef0720e377838dddbbc1c5c0d91b22d06c8f7defb647bed91b23df6c8dddbcb6456ed95b2ac66cb1be383658f8d95b2c756cadddbc3656c8d95b2be0⟩,
⟨83,5,[w 219,w 36,w 98,w 132,w 40,w 97],hints 0x11da3a3da6eef69ee377838dddbbc1c6c8f7defb647bed91b23df6c8dddbcb646caf69edb658f8d95b2c756cadddbc3656c8d95b2be08def69afb5f6ef071bbc1c6c8f7db23df6caaddb2ac6⟩,
⟨83,5,[w 408,w 36,w 98,w 132,w 40,w 97],hints 0x11da37b5f6ef0720e3776fad7db0b616c8f7defb646bed91b23766c8dddbcb646cb1be383656bed95b2b756cadddbc3656c8d95b2be07b4f6a3a35f838dde0e3777bed91efb6458cd955bb65⟩,
⟨83,6,[w 36,w 98,w 132,w 40,w 97],hints 0x32cd7e37b5f32b1d1ed3da3291d237bdd324d7ded35f56edde0c37756f071ed3da56f0720c3dc56eddded37756f071ba37d56edddafb5f56edddba36156f071afb615a6d91ed3645a6f7e0c3df5a6f7ded3df5a6d920c3645a0f7dafb5f5a0d91ba3645a6d91afb645a6f7dba37656ed91cfb6456eaddbbb7756eaddcfb7956ed91bbb6456ed95f236556eb59ed3da56eaddf23db56ed95ed36556eaddafb5f56ed95ba36556ed95afb6556eb59ba37556ed95c5b6556eaddbbb7756eaddc5b7856ed95bbb6556eaddb236456ed95efb6556ed95b236556eb4defbe0⟩,
⟨84,4,[w 402,w 83,w 96,w 81,w 103],hints 0x626d5daeb13640d5dacb20626c81903796aed95b2b6b65ac4d8a31466cc8190b21644d8db1b22626c8991363640c8991363644cdd91b23⟩,
⟨84,5,[w 83,w 124,w 96,w 672,w 81,w 103],hints 0xc4dabb5d8bad5e30b13640d5dacb20626c8190379640b5d5d320644d8db1b22626c89913636446616db22640c89913636aed95b2b6b65ac4d8a3146cab6d5d36566cc8190b2166ec8991b23⟩,
⟨84,4,[w 83,w 400,w 96,w 81,w 103],hints 0x8cf19daeb5d640de5bcb206f2c8190379644d8db1b22626c8991363640c89913638d2d95b2c5e6cb1863136566cc8190b2166ec8991b23⟩,
⟨84,5,[w 83,w 124,w 96,w 81,w 103,w 646],hints 0xd5dabb1362717630b5d574c81902d8640de5bcb206f2c81903795b6c899119a644d8db1b226c6c8991363640c8991363574d95b2adb8d2d95b2c5e6cb1863136566cc8190b2166ec8991b23⟩,
⟨84,5,[w 399,w 83,w 124,w 96,w 81,w 103],hints 0x119e30b57640d5dacb206f2c8190379644d8db1b226c6c8991363640c89913636aed95b2b6b6cb1863136566cc8190b2166ec8991b238bad5d89b13640de590379644d8d913635b6d955d365⟩,
⟨84,5,[w 657,w 83,w 124,w 96,w 81,w 103],hints 0x119e2eb13640de5bcb20626c8190379644d8db1b22626c8991363640c89913638d2d95b2c5e65ac4d8a31466cc8190b2166ec8991b236aed5e30b136f2c81bcb206c6c89b1b226caae9b2adb⟩,
⟨84,6,[w 83,w 124,w 96,w 81,w 103],hints 0x33ac4e2eb13339185abb573371862eb5d332c4dabb13574c81b5320574de5abb57574de5b5359574c81abb20574de589b13574c8230b20574c8189b20574de630b795b6c89abb225b6d8e2eb635b6d8dabb635b6c8a2eb225b6d8d89b135b6c8a30b225b6c8989b225b6d8e30b63574d8d90320574c895d322574c8990322574d8d6db63574ae9abb57574d95b5365574d95abb65574b6db536b574d9596b2d574b6d89b13574ae996b14574d9589b14574d959b336574ae990320574ae99b321574d9590321574ae99bb37574d9591322574d959bb23574b6d91323⟩,
⟨85,4,[w 569,w 101,w 87,w 100,w 44],hints 0x626d59ae31363cd59acb1e626c798f39f6acd95b2b9065ac4d8a31466ac798fb1f644d8db1b22626c899136363cc8991363644cdd91b23⟩
]
def nb13 : Array Node := #[
⟨85,5,[w 101,w 122,w 87,w 358,w 100,w 44],hints 0xc4dab35c8b6d5a30b1363cd59acb1e626c798f39f63cb5d68b1e644d8db1b22626c899136364467d63b2263cc89913636acd95b2b9065ac4d8a3146cab1d68b6566ac798fb1f66ec8991b23⟩,
⟨85,4,[w 101,w 648,w 87,w 100,w 44],hints 0x8cf19dae35c63ce7dcfb1e73ec798f39f644d8db1b22626c899136363cc89913638d0d95b2c5c6cb1863136566ac798fb1f66ec8991b23⟩,
⟨85,5,[w 101,w 122,w 87,w 100,w 44,w 395],hints 0xd59ab31362716e30b5c5a2c798f2f563ce7dcfb1e73ec798f39f58ec89911a1644d8db1b226c6c899136363cc89913635a2d95b2ac78d0d95b2c5c6cb1863136566ac798fb1f66ec8991b23⟩,
⟨85,5,[w 360,w 101,w 122,w 87,w 100,w 44],hints 0x119e30b5663cd59acb1e73ec798f39f644d8db1b226c6c899136363cc89913636acd95b2b906cb1863136566ac798fb1f66ec8991b238b6d5989b1363ce7d8f39f644d8d9136358ed9568b65⟩,
⟨85,5,[w 218,w 101,w 122,w 87,w 100,w 44],hints 0x119e2db1363ce7dcfb1e626c798f39f644d8db1b22626c899136363cc89913638d0d95b2c5c65ac4d8a31466ac798fb1f66ec8991b236acd5a30b1373ec79cfb1e6c6c89b1b226cab45b2ac7⟩,
⟨85,6,[w 101,w 122,w 87,w 100,w 44],hints 0x348c4e2db13347185ab3563451862db5c340c4dab3135a2c79c7b1e5a2e7dab3565a2e7dc7b595a2c79ab31e5a2e7d89b135a2c7a30b1e5a2c7989b1e5a2e7e30b9f58ec89ab32258ed8e2db6358ed8dab36358ec8a2db2258ed8d89b1358ec8a30b2258ec8989b2258ed8e30b6358ed8d8f31e58ec8963b2258ec898f32258ed8d63b6358eb45ab35658ed95c7b6558ed95ab36558eb1dc7b9058ed9596b2d58eb1d89b1358eb4596b1458ed9589b1458ed959ab3558eb1d8f31e58eb459ab1f58ed958f31f58eb1d9bb3758ed959132258ed959bb2358eb1d91323⟩,
⟨86,4,[w 500,w 90,w 93,w 89,w 79],hints 0x62ad5dae31563cd5dad31e62ac798f39f6aed95b2b9265cc558b31666ac798fb1f644d8db1b2262ac899136363cc8991363644cdd91b23⟩,
⟨86,5,[w 90,w 123,w 93,w 499,w 89,w 79],hints 0xc55abb5c868d5e20b1563cd5dad31e62ac798f39f63cba96a31e644d8db1b2262ac89913636446996f32263cc89913636aed95b2b9265cc558b3166cab796a36566ac798fb1f66ec8991b23⟩,
⟨86,4,[w 90,w 498,w 93,w 89,w 79],hints 0x89712dae35c63ce7dcfb1e73ec798f39f644d8db1b2262ac899136363cc8991363898d95b2c356cb1062136566ac798fb1f66ec8991b23⟩,
⟨86,5,[w 90,w 123,w 93,w 89,w 79,w 496],hints 0xd5dabb1562b0d220b5c5a8c798f2d863ce7dcfb1e73ec798f39f5bcc89911a8644d8db1b226c6c899136363cc89913635a8d95b2ade898d95b2c356cb1062136566ac798fb1f66ec8991b23⟩,
⟨86,5,[w 360,w 90,w 123,w 93,w 89,w 79],hints 0x112e20b5763cd5dad31e73ec798f39f644d8db1b226c6c899136363cc89913636aed95b2b926cb1062136566ac798fb1f66ec8991b23868d5d8ab1563ce7d8f39f644d8d913635bcd956a365⟩,
⟨86,5,[w 218,w 90,w 123,w 93,w 89,w 79],hints 0x112e1a31563ce7dcfb1e62ac798f39f644d8db1b2262ac899136363cc8991363898d95b2c3565cc558b31666ac798fb1f66ec8991b236aed5e20b1573ec79cfb1e6c6c89b1b226cab51b2ade⟩,
⟨86,6,[w 90,w 123,w 93,w 89,w 79],hints 0x356c561a315355105abb573531061a35c34ec55abb155a8c79c8b1e5a8e7dabb575a8e7dc8b5a5a8c79abb1e5a8e7d8ab155a8c7a20b1e5a8c798ab1e5a8e7e20b9f5bcc89abb225bcd8e1a3635bcd8dabb635bcc8a1a3225bcd8d8ab155bcc8a20b225bcc898ab225bcd8e20b635a8d8d8f31e5a8c896a3225a8c898f3225a8d8d6f3635a8b51abb575a8d95c8b655a8d95abb655a8b79c8b925a8d959732e5a8b798ab155a8b51973165a8d958ab165a8d959ab355a8b518f31e5a8b519ab1f5a8d958f31f5a8b519bb375a8d95913225a8d959bb235a8b7991323⟩,
⟨87,4,[w 84,w 99,w 78,w 491,w 82],hints 0x6eeef9e13776beef9e335f6bedf5b0b616c8f25e4b646c8dddbcb646bed91b23766caef9dfb656cadddbc3656bed95b2b756c8d95b2bca⟩,
⟨87,5,[w 84,w 99,w 136,w 417,w 78,w 82],hints 0xd7ddf3c6886efa23b5f6eeef9e13776fad7db0b616eeb10d6b776c8f25e4b646bed91b23766c8b697a3646c8dddbcb646caef9dfb656bed95b2b756cabb1623656cadddbc3656c8d95b2bca⟩,
⟨87,4,[w 490,w 84,w 99,w 78,w 82],hints 0x6faff5e337d6c8f25e4b64744d91b237d6caff5fa36571ad95b2b7d6c8d95b2bca6eef09fcb776c2d85bbb7d6c8de5b23776cade1b2b77⟩,
⟨87,5,[w 84,w 99,w 136,w 78,w 82,w 487],hints 0xef9df35f6bf10e23bc635edddbbac46eefe5fcb777f2dddbbbf95d8d91b22da6c8f25e4b64792d91b23c96c8dddbcb64588d95b2aeb6cb10e223658b0d95b2c486cadddbc3656c8d95b2bca⟩,
⟨87,5,[w 219,w 84,w 99,w 136,w 78,w 82],hints 0x112e23bbe6eeef9e13777f2dddbbbf96c8f25e4b64792d91b23c96c8dddbcb646caef9dfb658b0d95b2c486cadddbc3656c8d95b2bca886ef9afb5f6eefe5bbbf96c8f25b23c96cab11b2aeb⟩,
⟨87,5,[w 361,w 84,w 99,w 136,w 78,w 82],hints 0x112e21b5f6eefe5fcb776fad7db0b616c8f25e4b646bed91b23766c8dddbcb646cb10e223656bed95b2b756cadddbc3656c8d95b2bca77cefa23b5f7f2dddfcb77792d91e4b645d8d9562365⟩,
⟨87,6,[w 84,w 99,w 136,w 78,w 82],hints 0x364d7e21b5f36311ddf3be36111e21bc635cd7ddf35f588dddf9b77588fe5df3be588fe5f9bc2588ddddf377588fe5ba37d588dddafb5f588dddba361588fe5afb615b4d91df3645b4f25f9bc95b4f25df3c95b4d91f9b645b4f25afb5f5b4d91ba3645b4d91afb645b4f25ba376588d91cfb64588b11bbb77588b11cfb79588d91bbb64588d95e8365588baddf3be588b11e83bf588d95df365588b11afb5f588d95ba365588d95afb65588bbdba375588d95c5b65588b11bbb77588b11c5b78588d95bbb65588b11b2364588d95e4b65588d95b2365588b69e4bca⟩,
⟨88,4,[w 388,w 43,w 80,w 102,w 44],hints 0x676d5daeb3b682d5dad341676d05a0b9f6aed95b2b92694ced9e33c6a0d05a1342686d8db1b43676d0da1b63682d0da1b63686d49a2344⟩,
⟨88,5,[w 43,w 134,w 80,w 358,w 102,w 44],hints 0xcedabb5d8bad5e30b3b682d5dad341676d05a0b9f682b395cb41686d8db1b43676d0da1b636866d15f343682d0da1b636aed95b2b92694ced9e33c6caae5653656a0d05a13426a4d0da2344⟩,
⟨88,4,[w 43,w 381,w 80,w 102,w 44],hints 0x8cf19daeb5d682e7dcfb4173ed05a0b9f686d8db1b43676d0da1b63682d0da1b638d2d95b2c5e6cb186313656a0d05a13426a4d0da2344⟩,
⟨88,5,[w 43,w 134,w 80,w 102,w 44,w 526],hints 0xd5dabb3b67717630b5d572d05a0af0682e7dcfb4173ed05a0b9f57cd0da19b6686d8db1b436c6d0da1b63682d0da1b63594d95b2ab98d2d95b2c5e6cb186313656a0d05a13426a4d0da2344⟩,
⟨88,5,[w 520,w 43,w 134,w 80,w 102,w 44],hints 0x119e30b57682d5dad34173ed05a0b9f686d8db1b436c6d0da1b63682d0da1b636aed95b2b926cb186313656a0d05a13426a4d0da23448bad5d9db3b682e7da0b9f686d8da1b63572d9565365⟩,
⟨88,5,[w 218,w 43,w 134,w 80,w 102,w 44],hints 0x119e2eb3b682e7dcfb41676d05a0b9f686d8db1b43676d0da1b63682d0da1b638d2d95b2c5e694ced9e33c6a0d05a13426a4d0da23446aed5e30b3b73ed05cfb416c6d0db1b436cab29b2ab9⟩,
⟨88,6,[w 43,w 134,w 80,w 102,w 44],hints 0x372cee2eb3b371185abb5736f1862eb5d36acedabb3b572d05c8b41572e7dabb57572e7dc8b5a572d05abb41572e7d9db3b572d0630b41572d059db41572e7e30b9f57cd0dabb4357cd8e2eb6357cd8dabb6357cd0e2eb4357cd8d9db3b57cd0e30b4357cd0d9db4357cd8e30b63572d8da0b41572d0d5cb43572d0da0b43572d8d5f363572b29abb57572d95c8b65572d95abb65572ae5c8b92572d95a534a572ae59db3b572b29a533c572d959db3c572d95a8350572ae5a0b41572ae5a8342572d95a0b42572af9a9352572d95a1b43572d95a9344572ae5a1b44⟩,
⟨89,4,[w 85,w 94,w 40,w 518,w 91],hints 0x6eeef1e03776bcef1e335e6bcdf5b03606c8f25e4b646c8dddbcb646bcd91b23736caef1deb656cadddbc3656bcd95b2b726c8d95b2bca⟩,
⟨89,5,[w 85,w 94,w 129,w 357,w 40,w 91],hints 0xd79de3c68deef23935e6eeef1e03776fad79b03606eeb20ddb776c8f25e4b646bcd91b23736c8b7d6ab646c8dddbcb646caef1deb656bcd95b2b726cab55643656cadddbc3656c8d95b2bca⟩,
⟨89,4,[w 538,w 85,w 94,w 40,w 91],hints 0x6faff5e337d6c8f25e4b64744d91b237d6caff5f8b6571ad95b2b7d6c8d95b2bca6eef01fcb776c0d81bbb7d6c8de5b23776cade1b2b77⟩,
⟨89,5,[w 85,w 94,w 129,w 40,w 91,w 517],hints 0xef1de35e6bd1be393c637adddbbac86eefe5fcb777f2dddbbbf95ecd91b22d56c8f25e4b64792d91b23c96c8dddbcb64590d95b2ad56cb1be383658f6d95b2c736cadddbc3656c8d95b2bca⟩,
⟨89,5,[w 219,w 85,w 94,w 129,w 40,w 91],hints 0x11da393bc6eeef1e03777f2dddbbbf96c8f25e4b64792d91b23c96c8dddbcb646caef1deb658f6d95b2c736cadddbc3656c8d95b2bca8deef1af35e6eefe5bbbf96c8f25b23c96cab21b2ad5⟩
]
def nb14 : Array Node := #[
⟨89,5,[w 361,w 85,w 94,w 129,w 40,w 91],hints 0x11da37b5e6eefe5fcb776fad79b03606c8f25e4b646bcd91b23736c8dddbcb646cb1be383656bcd95b2b726cadddbc3656c8d95b2bca778ef23935e7f2dddfcb77792d91e4b645aad9564365⟩,
⟨89,6,[w 85,w 94,w 129,w 40,w 91],hints 0x380d7a37b5e37f1c9de3bc37d1ca37bc6378d79de35e590dddf8377590fe5de3bc590fe5f83c0590dddde377590fe5b8b7d590dddaf35e590dddb8b60590fe5af3605bed91de3645bef25f83c95bef25de3c95bed91f83645aaf25af35e5aad91b8b645bed91af3645bef25b8b73590d91cfb64590b21bbb77590b21cfb79590d91bbb64590d95e7b65590bddde3bc590b21e7bbd590d95de365590b21af35e590d95b8b65590d95af365590be1b8b72590d95c5b65590b21bbb77590b21c5b78590d95bbb65590b21b2364590d95e4b65590d95b2365590b7de4bca⟩,
⟨90,6,[w 621,w 0,w 6,w 3,w 62,w 4,w 2],hints 0x18abbc778c55abb646c8c55e4b15640de5bcb2062ac8190379640d91bcb20648d8db1b2462ac9192363648d8db2324640c919236389ad95b2c3765cc558b3166c8d95b2bca66cc8190b21670c9192b25636d7dafb1b62ac6d8db5f636d7db231b640c6d90361648c6d92449636cc98e31c⟩,
⟨90,7,[w 0,w 6,w 3,w 516,w 62,w 5,w 4,w 2],hints 0xc561fc3f62ac6dafb5f636c558db1b6bed5db236462b105afb1b6c8c6eb5c36778c54e131b614c6de4b64640de5bcb2062ac8190379636c8190361640d91bcb20640ade6b320648d8db1b2462ac9192363636c9192449648d8db2324648b1258b24640c919236389ad95b2c3765cc558b316664c6d8e31c6c8d95b2de76cb2da6b36566cc8190b21670c9192b25⟩,
⟨90,5,[w 0,w 6,w 3,w 62,w 335,w 9],hints 0x636ef1e231b6baf25e4b5d6c8c6da331b640ef1e0320636c8190361640d75a3b20648ef1df324636c9192449648d8db1b24640c91923636caef1deb65664c6d8e31c6bad95b2bca66cc8190b21670c9192b25⟩,
⟨90,6,[w 0,w 6,w 3,w 62,w 335,w 4,w 2],hints 0x21b3bc7787118db5f6bec6d8ab1b636d7dd73c9786f25e4c416c8c6dafb1b640de5bcb206f2c8190379636c8190361640de5bcb20648d8db1b246c6c9192363636c9192449648d8db1b24640c919236389ad95b2c376caef1deb65664c6d8e31c7aad95b2bca66cc8190b21670c9192b25⟩,
⟨90,6,[w 0,w 6,w 3,w 62,w 5,w 9,w 327],hints 0x87ec558ab1b6367118dbbc788c6db23156baf25e4b5d6bec6da331b62ac81904f2640ef1e0320636c8190361640d75a3b2062ac91924f2648ef1df324636c9192449648d8db1b24640c919236365cc558b3166caef1deb65664c6d8e31c6bad95b2bca66cc8190b21670c9192b25⟩,
⟨90,7,[w 0,w 6,w 3,w 62,w 5,w 4,w 327,w 2],hints 0x436b3f0d985436778ef0e331562ac6dafb5f636c298db1b38ad7d8db1b6beeb9e4b646c8ef1e4c416bec6dafb1b640de5bcb20b48c81904f26f2c8190379636c8190361640de5bcb20648d8db1b24962c91924f26c6c9192363636c9192449648d8db1b24640c919236389ad95b2c379acd95b2cb66caef1deb65664c6d8e31c7aad95b2bca66cc8190b21670c9192b25⟩,
⟨90,7,[w 511,w 0,w 6,w 3,w 62,w 5,w 4,w 2],hints 0xc561fc3f62ac6dafb5f636c558db1b6beeb9e4bbb792c55afb1b6bec6d903796f2c818ab20640de58db20640d85903796f2c81923636c6c918ab24648d8d8db24649125923636c6c9190324648d8e26b656cb0dd9731562cc599931b638c71eab656caf299b320642c859c32464ac9676436778c55afb1b6bec6db23646f2c81bcb206c6c91b1b246cb359b2cdb⟩,
⟨90,6,[w 329,w 0,w 6,w 3,w 62,w 5,w 9],hints 0x18dbbc788c6db23bb778d91afb1b6c8c6d903bc780c818db20640d85903646b4c81923bc77cc918db24649125923636c8c9190324648d8db2bbc77ad959931b638c71b23656cadb59b320642c859c32464ac958abbc86cc558db15636d7daeb15640c5590379648c559236362acb98b316⟩,
⟨90,7,[w 329,w 0,w 6,w 3,w 62,w 5,w 4,w 2],hints 0x436778ef0e4b1b6bed7d8db5f636c6dafb576c8eedde3646bec6db231b640de5bcb206f2c8190379636c8190361640d91bcb20648d8db1b246c6c9192363636c9192449648d8db2324640c919236389ad95b2c376caef1deb65664c6d8e31c6c8d95b2e4c66cc8190b21670c9192b2586d67e1b30a62ac558db5f636d7de4b64640de590379648d8d9236396cd966b365⟩,
⟨90,6,[w 38,w 0,w 3,w 62,w 5,w 9,w 4],hints 0x778c558ab1b636d7d8dc49892c6db23156bac55b23c9792d91afb1b6c8c6d8ab20640de590436876c818db20640d85903646b4c819731562cc59b2c3686ed959931b638c71b23656cadb59b320642c858ab24648d8e1cb24636c9192449648d8db2324640c9192363648ce192b25⟩,
⟨90,6,[w 0,w 6,w 62,w 5,w 9,w 4,w 156],hints 0x640c559037986cc81e0315640c6d9036162ac6d8db5f63711da431b6c8c81ad3206c8c55aeb156c8f25e4b646bec6db231b640c919236362ac91923636490ed5bb24636c9192449648d8db232466cc8190b2165cc558b3166cb0ee1e365664c6d8e31c6c8d95b2b6d670c9192b25⟩,
⟨90,7,[w 0,w 6,w 3,w 62,w 5,w 9,w 4],hints 0x2cfcf27790d98ab156bec558ab1b9d8c6d8db15636d7e7635f6370d98dc479d911e23c3688ec6e7631b6c8725b23c962ac55e49c66bad918ab156c8c29b23c986cf25e4b0a792d921b364792d7dafb64636c6db235f6c8f258db1b6f2c558ab2056ec8190315640de55bb79640add902b786d0d8e62b7876c821b3209d8c6d8db206bec819031b6413b1afb61640db1903796c8d91bcb6c6b4c81b23206c6c558ab24d36c9192315648d8f4db636491b9921cb86d0db4dc6e872c921b324d36c6d8db2488ec919231b6493b223c49648d9192363792d8db1b646c8c91e4b246c6c8190324d36c9192320648d8f4db636cacb99769c62ac56df32e62cd958ab166cb135b2e9c86d0dadf44d86ed961b365b7ccc999365636c6db2b32639a718db1cb7cd91b23656d8d95b2b646cba71b636d6cacd99b69c640c82df336642d9590321b7cce19c365648c91b2b3864ba6d92325⟩,
⟨90,8,[w 0,w 6,w 3,w 62,w 5,w 4,w 2],hints 0x56ec561b3159e4ef15bbbc9e4ef21b3bc56ec54e6b15614c6e1b31b614d7d8535f614d7e1b35f614c6d8531b614d7d8ab15614c6dde31b614c6d8ab1b614d7dde35f615579853579acd921b364394d91de364390f258ab1538ef25de3c9386d918ab15614f25afb5f614d918db1b614d91afb64614f258db1b56ec815bb209e4de61b3799e4de55bb799acc821b32056ede58ab1556ec81de32056ec818ab2056ede5de379614c298db1b614c81afb20614c818db20614c29afb619acc8181b209e4de5b23649acde581b799acc81b2320962c9237324bd6d8e1b363962d8e37363bd6c921b324962d8d8ab15bd6c91de324962c918ab24bd6d8dde3636157ad8db1bbd6c9223b24614c918db24bd6c2a23c49962c91b2324bd6d8de4b63962d8db2364bd6c91e4b24962d8d90320bd6c92f5b24962c9190324bd6d8ef5b639ad35a26c4d9acd961b3659acd9626b659ad7b21b4379acd959732e9ad7b18ab159ad359973169acd958ab169ad359993329acd958db1b9acd959931c9ad7b18db1c9ad359b23649acd95e4b659acd95b23659ad7b1e4bca9acd959b3369ad7b1903209ad3599b3219acd95903219ad3599c3389acd95923249acd959c3259ad7ad92325⟩,
⟨90,7,[w 38,w 0,w 3,w 107,w 5,w 4,w 2],hints 0x18abae62aef1abb57778eb9aeb156aec558db57636d7dd735f6bed5dafb1b75cc6dafb1562ac6dde31b636c558db5f778d7f14b576aed921a3646c8d5db22b78690d9b231562af261fbc9792c558ab6487ed91e4b1b636d9224b646c8c6d8dbc9892f259036c640de5abb576f2db1ad3206aec81bcb1562ac81de320640c5590379778de714b1b636c81afb20640c6d906296bed871161f63cc81b2320c40d5dabb656d8d95b2b576cb7f1b636d6cacb9975fc62ac571032e62cd958ab16c40cc999365636c6db2b326397f18db1cc40d91b2365792d95b2b646cb7f1e4bca6cacd99b5fc640c8310336642d9590321648d5d9236375cd8db1b576c6c91d73246c6c558ab24778c9192315648d8dde363c52c6d8db24892c919231b6498a624c49c52d91b2324792c91923646498a5e4bc96c6c8190324d52c9192320648d8d5bb63648d9592338c40ce19c36564ac92fe325⟩,
⟨90,6,[w 38,w 0,w 107,w 5,w 4,w 156,w 2],hints 0x640d5dad32062ad5daeb15640c5590379636d7dafb1b640c6d9036162ac6d8db5f6aed91b243b640c799036462af258ab64636d918dbc96aed95b2b6d66cc8190b2165cc558b316664c6d8e31c6c8d95b2bca648d8db1b24640c919236362ac9192363636c91924496c8c91923c9648ce192b25⟩,
⟨90,7,[w 38,w 0,w 3,w 107,w 5,w 9,w 4,w 2],hints 0xc55abb5d75cd5dde315636d7dafb1b62ac6d8db5f63712624b1b6aed91b21cb62af258ab646c8f25e4b64636d918dbc9640d5dad32062ac8190379640adce8320636c819036163cc81abb656cadb59731562cc59b2dfcc40d959931b638c71b23656caf299b320642c85923636c6c918ab24648d8f01324636c91924496c8c91923c9640c9192363648ce192b25⟩,
⟨90,7,[w 0,w 6,w 107,w 5,w 9,w 4,w 156,w 2],hints 0x3206aed69903156aed7590315640de5d9357c4cc81e0315636d7dafb1b640c6d9036162ac6d8db5f63711e23b1b6aed91b21cc640c799036462af258ab646c8f25e4b64636d918dbc9648d8db1b24640c919236362ac919236364874351b24636c91924496c8c91923c96aed95b2b6d66cc8190b2165cc558b3166cba9302365664c6d8e31c6c8d95b2bca670c9192b25⟩,
⟨90,8,[w 0,w 6,w 3,w 107,w 5,w 9,w 4,w 2],hints 0xc5677b159e4d5dabcf29ded76b34ef75cc0dabb57a693c9de30362ac558db57636d7e7635f6bed5dafb1b9d8c6dafb1562ac6e7631b636c558db5f9d8d7d8db0a63711e7644788ec2a23b1b9d8c6e763576aed92763646c8d5db22b79d8735b231562af26763c9792c558ab649d8d91b230a6c8f26763c9792c29e4b649d8d91e4b1b636d9223b646c8c6d8dbc988ef259036c640de5abb576f2db1ad3206aec81bcb1562ac815bb20640c559037956ede5902b7640add5bab73a4add5c32056ec827631b636c81afb20640c6d904ec6bed8672ce563cc81b2320648d5d92363b84d8db1b576c6c92e13246c6c558ab24b84c9192315648d8ee13636493cd921d1bf673ee14f39e6c92fdb24b84c6d8db2488ec919231b6493b223c49b84d91b2324792c91923646493b1e4bc96c6c8190324b84c9192320648d8ee13639cad5dabb656d8d95b2b576cb70db636d6cacb9975c362ac5672b2e62cd958ab166cac0db2dc39cb3d272b03606d9672b659cacc999365636c6db2b3263970d8db1c9cad91b2365792d95b2b646cb70de4bca6cacd99b5c3640c8272b36642d95903219cace19c365648c91b2b3864b70992325⟩,
⟨90,8,[w 77,w 0,w 6,w 3,w 107,w 5,w 4,w 2],hints 0x13ca77baa9deeb9d73159dec558dc34636d7dd735f6bf0d1afb1b75cc6dafb1562ac6eb5b1b636c558db5fad6d7eb5bae75cd921a3646c8eb9b22b78690d9b231562af26b5bc9792c558ab64ad6d91e4b1b636d9223b646c8c6d8dbc988ef25903eb640de5d73796f2fadbcb2075cc81bcb1562ac8277b20640c559037956ede6b5b1b636c81afb20640c6d9056b6bed86b356663cc81b2320648f5d9236375cd8db1bd76c6c91d73246c6c558ab24bfac9192315648d8efeb63bfac6d8db2488ec919231b6495ae23c49bfad91b2324792c91923646495ade4bc96c6c8190324bfac9192320648d8efeb63accf2de5b6575cd95b2bcb6cb7f9d73af6cacb9975fe62ac56b332e62cd958ab16acccc999365636c6db2b326397f98db1caccd91b2365792d95b2b646cb7f9e4bca6cacd99b5fe640c82b3336642d9590321accce19c365648c91b2b3864b7f5923259cb3bdabb0375cd5e834ef778c0d8ab15ad6d7dafb0a636c6d8535f6bf5ad8db1bad6d91b230a792f25853646c95ade4bc956ede5bccef640c815bb796f33bd90320bfad8db1cf3648c9279b636c77f592324accd95b2b03accc0d81b656cb59aff4f4⟩,
⟨90,9,[w 0,w 6,w 3,w 107,w 5,w 4,w 2],hints 0x3a8c55d731556eef1abb5756eef1d735d3a6c55abb15614c6dabb1b614d7dd735f614d7dabb5f614c6dd731b614d7d8ab15614c6dde31b614c6d8ab1b614d7dde35f614c29abb57614d921a364614d91abb6461473a1a436614d918ab15614f261fbc9614f258ab15614d921fb64614f258db1b614d9223b64614d918db1b614f2623bc956ec81b632056ede5abb5756ede5b635a56ec81abb20570de58ab1556ec81de320570c818ab2056ede5de379614c298db1b614c81afb20614c818db20614c29afb61606c0d81b1e606c81b23209e6c91abb249e6d8dd73639e6d8dabb639e6c91d73249e6d8d8ab159e6c91de3249e6c918ab249e6d8dde3639e73cd8db1b9e6c9223b249e6c918db249e6c2a23c499e73cdb23649e6c91e4b249e6c91b23249e6c29e4bc99e6d8d903209e6c9279b249e6c91903249e6d8e79b63606c0dabb57606d95b6365606d95abb656073d1b636d606d959732e6073d18ab15606c0d97316606d958ab16606c0d99332606d958db1b606d959931c6073d18db1c606c0db2364606d95e4b65606d95b23656073d1e4bca606d959b3366073d190320606c0d9b321606d9590321606c0d9c338606d9592324606d959c3256073cd92325⟩,
⟨90,8,[w 0,w 6,w 3,w 445,w 5,w 4,w 2],hints 0x56ec55d7315a18ef1abb57a18ef1d735d56ec55abb15614c6dabb1b614d7dd735f614d7dabb5f614c6dd731b614d7d8ab15614c6dde31b614c6d8ab1b614d7dde35fa04c0db636ca18d91abb64a04d91b6364a04c0dabb57570d918ab15570f25de3c9570f258ab15570d91de364614f258db1b614d91afb64614d918db1b614f25afb5f56eaddb636ca18dddabb57a04dddb637756eaddabb5756eddd8ab1556efe5de3bc56efe58ab1556edddde377614fe58db1b614dddafb5f614ddd8db1b614fe5afb5f614c2aaf320a04dddb23209f0c91abb24c14d8dd73639f0d8dabb63c14c91d73249f0d8d8ab15c14c91de3249f0c918ab24c14d8dde3636158298db1bc14c9223b24614c918db24c14c2a23c499f0d8db2364c14c91e4b249f0c91b2324c14d8de4b63c18d8dbbb63c14c91fcb249f0c91bbb24c14d8dfcb63a05409abb57a04d95b6365a04d95abb65a0582db636da04d959732ea0582d8ab15a0540997316a04d958ab16a0540999332a04d958db1ba04d959931ca0582d8db1ca04d95b2365a0582de4bcaa05409b2364a04d95e4b65a04d95c5b65a0582dbbb77a05409c5b78a04d95bbb65a054099c338a04d9592324a04d959c325a0582992325⟩,
⟨90,9,[w 602,w 0,w 6,w 3,w 5,w 4,w 2],hints 0x612c55d7315612ef1abb57612ef1d735d612c55abb15616c6dabb1b616d7dd735f616d7dabb5f616c6dd731b616d7d8ab15616c6dde31b616c6d8ab1b616d7dde35f56ec81c8b20602dddabb57602dddc8b5a56ec81abb20572ddd8ab1556ec81de320572c818ab2056edddde377616fe58db1b616c81afb20616c818db20616fe5afb61ab8c91abb24ab8d8dd7363ab8d8dabb63ab8c91d7324ab8d8d8ab15ab8c91de324ab8c918ab24ab8d8dde363ab95718db1bab8c9223b24ab8c918db24ab8c2e23c49ab8d8d90320ab8c91fcb24ab8c9190324ab8d8dfcb63606c0dabb57606d95c8b65606d95abb65607575c8b92606d959732e6075758ab15606c0d97316606d958ab16606c0d99332606d958db1b606d959931c6075758db1c606d959b33660757590320606c0d9b321606d9590321606c0d9c338606d9592324606d959c32560757192325606c0d81b6c606d91abb645a6d91f8364572f258ab155a6f25f83c9572d918ab15572f25ba376572d918db1b572d91ba364572f258db1b56ed91bbb64572c2990320572759bbb7756ed9190320ab8f25bd37cab8d9192324ab8d91bd364ab8f2592324606f26aebca606d91b2b65606d9181b64606f25b2b65⟩,
⟨90,6,[w 331,w 0,w 1,w 7,w 3,w 23,w 2],hints 0x626d5ddab136d4d5dad35a626c4589b776aed8db1bb0626c4989b636c6de9b0b636aed91b236c676c4d8ab156c8dddbcb646c6d91b237c6aed95b2b6b65ac4d8a3146cadddbc3656c6d95b2b7b6c8d95b2bca760d5de2357788c4e24b13788ddd8f31e788d8d91322792d91e4b64788d95e2b65⟩,
⟨90,7,[w 331,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x626d5dd83136aeec1abbb5627125899d86d4d5dad35a626c4589b777f6dddbbbfb6aed8db1bb0626c4989b636bed8db1b7a6ccd8dabb646c8db19db1362ac55e4b646c8f25b23776f2d91b1b646c8df1abb656cadad96b13628c522cb656cb129b2b776f0d95b1b656cadedb23656caf29d8357760d5ddf3138935e224de17f6ddd8f31ec88d8d91322792d91e4b6460ad9651365⟩,
⟨90,7,[w 116,w 0,w 1,w 203,w 3,w 5,w 4,w 2],hints 0x760d5ddf3576aeec1abbb787eef9e23c46d4d5db53577e6ef9e13c27f71255e3fb644d5db5322624c89913be632c898f3226aed91b236c6c8f25e4b64792d91b23c96c8feebeb64686c89923246aed95b2b6b6caef9dfb658b2d95b2c4a6cafedfe36566ec8991b236c8d95b2bca6aed8db1bb0626c4dafb636c6fedb33636c6c8b223226c8d8db23c96cad8db2cad⟩,
⟨90,7,[w 0,w 1,w 203,w 7,w 3,w 23,w 4,w 2],hints 0x3b06aef11abc346aeed5abb13626da9abb6a6aefd9e23c778efee24ab87f6d5db1b63760d8de23c66c6d8e24cac6c6d8dfdb616d4d5db53573b0f124d3c4bc3126ea44963cc79913226aed91b236c6c8f25e4b646c91255cb646c8fee57b646c6d91b23c96c961a4d3646aed95b2b6b6caf11e2b656cb126253656cafedfe3656c6d95b2d886cb33ac33656c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 203,w 7,w 3,w 5,w 4,w 2],hints 0x313760c4ddf3576aeef9d835d626d5d89ab76aed5e24bb0761125abb5756eec1daab9626c4e24bbe77d12589b133b6ef9e22b76d4da9fdb576aefedb536a56ed5dabab9626c4dfdbbe77cfed89b1356eef9e13fb56efee57c498932bd5babc7f7125fdab76aed5db1bb06c6d8dabb6356eec1d8363626c4ced3be77caf189b136c6ef9b1cac958d7db1c496c6d8d5bb6395cfedfdcae95cd995bb6a6d4c25abb57612da9b52b76aed5cecb13627269df3be934c4d89ab777cefaa2ab7a8b28a24c49c46add8f4a27f6c7b38cae645289b1b22960d5dabb646d4d91b23576c974db536c6c8ced9dbc9626c4de4b3b62ad9189b1579374de4b64892d91b25d36c8f2624bc96c974db25d37f6fee57dd395ed91fdb64792d8db1b64928d91b23636c8f264a3c96c974db25d39452895bdd3572d9251364ba6d5dabb656d4d95b2b576cb2b5b536b6cacb596cad626c4ee9b2d628d9589b14ba71662cb65892d95b2c596cb2b624c4a6cb025b2cad7f6feee9c097f8d95fdb65ba6d8db1b65ba6d95b2b636cb2b6e9cad6cb289b2cadba6c16e9ca2944d96e9b65ba6d91b2365792d95b2b646cb74de4bca⟩,
⟨90,7,[w 41,w 0,w 1,w 332,w 7,w 3,w 4,w 2],hints 0x3b06aeef9abb6a6aeda9abbf677cf1de3b576c6d8dd836377d10db1b7a6f4d8e36b578dad5d89b1356efeebf3fb644c89abb646c8db1b23c9792d91b23fb986d91b1b646c8df1b2576572d91abb656cadadb2bbe77ed95b2bfb7f8d95b1b656cadedb2d46aecd95b23656caf29abb6a6aedaa1fbbe788f118f31e6c6d7db1b7a8939db1fc496c8f25b23c96cb165b2c4a⟩,
⟨90,8,[w 0,w 1,w 332,w 7,w 3,w 5,w 4,w 2],hints 0x538760ec1df3576aeef9d83bea70d5dabd386aed5e24bb0761125abb57a70ec1daabc87f0fe24bbe77d1261fbc499aef9e231e6d4c79bbb576aedddb535a63cd5d8f3777e6ddd8f3be63cc79f9b1e6eeef9bbbfb3bafed8f44963cc795e31e7f7125fdd386aed5db1bb06c6d8dabb63a70ec1d8363a70d8e9c3be77d4295dc4399b335afb63892d8db1b1e63cde9fdb7a6f4c798f3637f6d8e9c46d8dac25abb576131b636d386aed5f242bb627289df313a52b2e94ca28931255bb1e63d2b9bbb7795cc798f2b76eeddf3949a645289b1b22988d5dabb646d4d91b23576c9761b536c6c8ef9b23c97e6f25e4bbe792d91f9b64793761e4b64892d91b25d86c8f2624bc96c8d05a0dd863cc7a61b41640d918f320792d8db1b646f4d91b23636c8f25bd37c6c9761b25d89452895f5d8572d9251364bb0d5dabb656d4d95b2b576cb339b536b6caf41b2cce77cefaec3d077ed95df365bb11662cb65892d95b2c596cb33a24c4a6cacd59acce63cc7aec33563ed958f31fbb0d8db1b656f4d95b2b636cb339bd37b6cb289b2ccebb0c16ec4a2944d96ec365bb0d91b2365792d95b2b646cb761e4bca⟩,
⟨90,6,[w 0,w 1,w 7,w 3,w 32,w 4,w 333],hints 0x626ef9df3136aeed624b576aec4daeb1363ced5dcb1e626c798f37763cd5dad31e644ed5b1b22626c89913be644d55abb2263cc89913fb6c8f25e4b64676c4d8ab156aed91b236c682c7990320686c89923246caed5db36565ac4d8a3146aed95b2b6b66ac798fb1f66ec8991b236c8d95b2bca⟩
]
def nb15 : Array Node := #[
⟨90,7,[w 0,w 1,w 7,w 3,w 5,w 4,w 333,w 2],hints 0x760d5d89b576bac4d89bbe77cc4dabc496ae77ebd4498937a589bbe626f118f3576b4c798f3fb7f6c7989b1e63cdddfdb1e63cfed913556aec89916366c6c8989b22644ef98cb2263cc89913fb6aed91b236c6c8f25e4b64676c4d8ab15792d91b23c9682c7990320686c89923246aed95b2b6b6cac165136565ac4d8a3148b2d95b2c4a66ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 116,w 41,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x3b06aeef9abb6a6aeda9abbf677cf1de3b22760d5d91312644ef98bb22644fedabb646c8db1b23c9792d91b23fba44d91a1b22648c91abb656cadadb2bbe77ed95b2bfb7f8d959bb22646c8db23656caf29abb6a6aedaa1fbbe788f118f31e892c8a94b226c8f25b23c96cb165b2c4a6aeec1abbb0626c4d5bbfbafcfedb1b226c8f25b23c96cb5d9b2d46bc312718449⟩,
⟨90,6,[w 116,w 0,w 1,w 7,w 3,w 32,w 9],hints 0x6aeef9e235763cef9e131e63cd5dad31e644ef9dbb22645125abb2263cc89913fb6c8f25e4b646aed91b236c682c7990320686c89923246caef9dfb656aed95b2b6b66ac798fb1f66ec8991b236c8d95b2bca8dec4d89b5d6aec4dbbb1e626c79b1b2262ac559db13628c5196b13⟩,
⟨90,7,[w 116,w 0,w 1,w 7,w 3,w 32,w 4,w 2],hints 0x3b577cef8f13576af0fddf3c4788c79bbb7763cddd8f31e6eec79bbb7763cc89dabb7644c49913be64512694b2263cc89913fb76ad91b23ef6c8f25e4b64792d91b23c9682c7990320686c899232479cd95b2bb66caef9dfb658b2d95b2c4a66ac798fb1f66ec8991b236c8d95b2bca3beed584bb5626c4ef4c49c87125bbb1e6eec79b1b226c8f25b23c96cb69db2cdf⟩,
⟨90,7,[w 116,w 0,w 1,w 7,w 3,w 5,w 9,w 2],hints 0x1d83576af125ab9e287eef9e23c463cd5dad31e63cef9e131e7f6c798f3fb6454d9abb22644ef95db22632c898f322644fedabb646c8db1b23c9792d91e4b646c8f25a0b1e640c81a1b22648c91abb656cadadb2bbe77ed962cb656cb1299ab1e63ec7d9bb22646c8db23656caf2989b5d6aec4e37b13b78c4dbbb1e626c79b1b2262ac559db13628c5196b13⟩,
⟨90,8,[w 116,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x49a760ec1df3576aeef9d83be3c8d5dababc6aed5e24bb0761125abb573c6ec1dac9a87f0fe24bbe77d1261fbc4934ef9e231e6d4c79bbb576aedddb535a63cd5d8f3777e6ddd8f3be63cc79f9b1e6eeef9bbbfb3c2fed8f44963cc795e31e7f7125fdb226aec8a9b3b07614d9abb57644ec19149a576c499149a6454e1df3bea534a58cb22892c895e31e63cc89fdb22644c79911da7f6fee91b576aed91b53646c8d5db26726d4db1b23be6c8f25f9bc9792ef9e4b647e6d91e4e72792d9224b646c99c9b23c9892f25b23416839c98f31ea44d059036463cc81e4b43686d91913226c8d0d923c9644c93393576aed95b53656cad5db2d2a6d4dadb2bd06cb4a9df3bece4f41dfb6577cd97394598b2d9624b656cb165b2d2a893129b2b3566b4a98f31ece4cd58fb6563cc7f3933766ed95913226cacdd91d2a644c8f393646c8d95e4b656cad91b2e72792f28f03576aec25d83b0612d5dabc9a760ec30bc9a627289df31399b26a66ca28931255bb776ef2b98f31e95cdddbbc9a63cc7aec5386c728991322944d91b2672792f27393646c9289e4bc9ce4d95b2ca2ce528a513656cb9ca95305⟩,
⟨90,6,[w 302,w 0,w 1,w 7,w 3,w 23,w 2],hints 0x868d5ddab5763cd5dad31e6eec798f377644d8db1b22632c899136363cc89913636aed91b236c6c912638b64682c7990320686c89923246aed95b2b6b6cb1262536566ac798fb1f66ec8991b236c8d95b2bca760d5de2357626c4e24bc463cddd8f377644d8d91363792d91e4b64788d95e2b65⟩,
⟨90,7,[w 302,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x760d5dd83576aeec1abbb58df126249e663cd5dad31e6eec798f3777f6c798f3fb644d8db1b226c6c8991363632c898f322644d8dabb646c8db1b23c9792d91e4b646c8f25a0b1e640c81a1b22648c91abb656cadadb2c6f8e0d962cb656cb1299ab1e63ec7d9bb22646c8db23656caf29d8357760d5d89b138935e224e7b63cddd8f377644d8d91363792d91e4b6460ad9651365⟩,
⟨90,7,[w 41,w 0,w 1,w 40,w 7,w 3,w 4,w 2],hints 0x31377cef989bee760ee5dcb1377cc4de3b227610e189b22644ef98bb22644fedabb578dec4e37b1356efeebf3fb6c6c89d83646c8fbd9db1362ac55b23fb9b8d91a1b22648c91e4b646c8f25e63656caec596b13628c51b2bfb7f8d959bb22646c8ebb3656cb519b23656caf2a1a3b076aed61fb13788c4d8f31e892c8a6f3228939f720c496c8f25b23c96cb165b2c4a⟩,
⟨90,6,[w 0,w 1,w 40,w 7,w 3,w 23,w 9],hints 0x189bc476ac4d8f3c478ec7989b1e63cddd913c475ac898cb226451258f322644fedabbc4d3cd5dabb136bac4dabb1e6b4c79b1b226c8f25e4b64676c4d8ab15682c7990320686c89923246aed91b236c6caf11e2b6565ac4d8a31466ac798fb1f66ec8991b236aed95b2b6b6c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 40,w 7,w 3,w 23,w 4,w 2],hints 0x3b0788f10f4c34760ed5dab13626c79bbb7763cddd8f31e6eeddd8f31e6eec89d8438578c89913c4632c899144963cc89913fb6aed5cf33c4934f133dc49bad125bbb1e6eec79b1b22760d91b23ed6c8f25e4b646c91255f364682c7990320686c8992324792d91b23c9798d95b2bb16caf11e2b656cb1262536566ac798fb1f66ec8991b23b0cd95b2cce6c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 40,w 7,w 3,w 5,w 9,w 4],hints 0x77cc4d89c496267a61a3b076aed589b1e63cddd8f3b0768c79fdb1e63cfed89b226454e1913b0870c898cb2263cc89913fb6aec4daeb136aeec34fb57ba2d5dabb1e6b4c79b1b22676c4d8ab156c8f25e4b64792d91b23c9682c7990320686c89923246aed91b236c65ac4d8a3146caec1d8b658b2d95b2c4a66ac798fb1f66ec8991b236aed95b2b6b6c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 40,w 7,w 3,w 5,w 4,w 2],hints 0x313760c4ddf30977cef9d83be6267ad89b098690d224bb07611261a3b59bcec1daabc626c4e24bbe77d12589b133d4ef9e231e7d8c79bbbb06eedddf637763cec18f377626c4d8f3be63cc7989b1e6eeef9bbbfb3d0fed8f44963cc795e31e7f7125fdb22576c8984bb0760c2584c38578c4d89b2277cc89913136454e1df3be9bd3798cb22892c895bb1e63cc89fdb22644c79912b77f6fef2cabb6af289d83573cf1be37c9a626c4e4d46f8df4e189b13a62c2698ca28931255bb776ef2b98f31e95cdddbbab763cc7b3bb096c728991322612ec1d83647d8d91b23b06c9789f63ed6c8ced9dbc9626c4de4b3b62ad9189b15793789e4b64892d91b25e26c8f2624bc96c8d05a0de263cc7a6e341640d918f320792d0da1b64644c89b2343648f2591324793789e4b64944d91b25e26c8f26513c9bc4f31e6365760d95b2bcc6cb37dd83b16cacb596cdf626c4ef132d628d9589b14bc51662cb65892d95b2c596cb37e24c4a6cacd59acdf63cc7af133563ed958f31fbc4cdd9bb65644c89b2b3764737d91323bc528a51365bc4d95b2ca26cb37ef1305bc4d91b2365792d95b2b646cb789e4bca⟩,
⟨90,6,[w 0,w 1,w 7,w 71,w 86,w 4,w 2],hints 0x772d69aeb5d63cd69dcb1e626c79b535a6eefedfdb776eec79fdb1e644d8db1b226c6c899136363cc8991363644de9b0b226b4d91b24366c8f25e4b64682c79903206c8dddbcb64686c89923246b4d95b2bba6cb0fe2036566ac798fb1f6cadddbc36566ec8991b236c8d95b2bca⟩,
⟨90,6,[w 334,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x189bac76ac4d8f3776eec7989b1e63cddd913636c6c8989b22644d8d8f322644d8ddab646c8fbd9db1362ac55a0b1e640c81a1b22648c91e73656caed996b13628c519ab1e63ec7d9bb22646c8db23656caf29abb5787ec4de23136eec79bbb1e6c6c89b1b226c8f25b23c96cb165b2c4a⟩,
⟨90,6,[w 0,w 1,w 7,w 3,w 86,w 9,w 2],hints 0x1d835d626d7624b13626f1224b136ded75ad35d6eefedfdb7763cc7989b77644d8db1b226450fe21b22626c899136362ec89913636bad91b236c6c8f25e4b64676c4d8ab156c8dddbcb64686c89923246bad95b2b6b6cb0fe2036565ac4d8a3146cadddbc36566ec8991b236c8d95b2bca⟩,
⟨90,6,[w 77,w 0,w 1,w 7,w 3,w 86,w 2],hints 0x626ed5d83137dcdddbbbb963cc7989b77644d8db1b22626c899136362ec8991363760d91b23ef676c4d8ab156c8dddbcb64686c8992324798d95b2bb165ac4d8a3146cadddbc36566ec8991b236c8d95b2bca6bad75e23136eefedbbbfb6c6c89b1b226c8f25b23c96cb101b2c3f⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 86,w 4,w 2],hints 0xf83b07610fdabb5787eec1ae9ef6aed74f73b076b125abb57892ec1d82ce6aed5f4cab86271261fb13570da9b53776aed5dbbb6a6b47b5abb5a6eeae1bbbfb87efedfdab87f6dde1fb776efabd8f3fb892c79fdea57f6dde24b77644d5d91363760d8db1b576c6c89d83226c71bdb1b2287ec899146f644d8e1fb636c7565b1b22892c89914ff644d8e24b636c6ddd8bb227f6c8991377644d8dfdb639a6d5dabb646d4d91b23576c9ac1b536c6c9185b23c987ef25e4c61792d921fb646c9ac1b23c9892f25e4eb0792d9224b646c8e7db26b06eedde6939f6f2d91bbb64792d0da1b64644c89b2343648f2591324d60d5dabb656d4d95b2b576cb95db536b6cb149b2e5787f0ff58452880d961fb656cb165b2e5789312b584598b2d9624b656cae2db2e576eeddf5838b6f0d95bbb65d60cdd9bb65644c89b2b3764795d91323d60d91b2365792d95b2b646cbac1e4bca⟩,
⟨90,6,[w 326,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x1d6357788d5d8f3576b4c79bbb1e63cddd913636c6c89b1b22644d8d8f322644d8dabb646c8db1b23c9792d91a0b1e640c81a1b22648c91abb656cadadb2bc478ad959ab1e63ec7d9bb22646c8db23656caf2a1a35776ad5d89b1363cddd8f377644d8d91363892d9284b64892d9625365⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 359,w 4,w 2],hints 0x189c34626ef9abb5777d0d1aeb136aec4f502b86d5125abb573e4ef9e2449626c4e24bbe77cb3989b1363cadd8f3fb6aed5dfdd5b6b4c79abb1e570c4d89b1e77cc798f31363cadddf3c763dacd8f3fb892dddfdea67f6c7a24b1e644d5d91363868d8db1b576c6c8a1a3226c6c4d89b2277cc8991313644d8ddf3636455899137a892de9bd5046bec8a24b226c6c798f3227f6c899131e644d8dfdb63ab6d5dabb64868d91b23576c9ad21a4366c8ced9dbc9626c4de4b3b62ad9189b156c9ad1b23c9892f25e4eb4792d9224b646c8d05a0eb463cc7a71b41640d918f320792d0da1b64644c89b2343648f2591324d68d5dabb65868d95b2b576cb9961a4356cacb596e65626c4f5a32d628d9589b146cb165b2e6589312b5a4598b2d9624b656cacd59ae6563cc7b5a33563ed958f31fd68cdd9bb65644c89b2b3764799591323d68d91b2365792d95b2b646cbad1e4bca⟩,
⟨90,7,[w 41,w 0,w 1,w 7,w 137,w 4,w 2],hints 0x56eec1d83c76aed5de3bb06baaddabb5d56efb9f73fb6aed5dfdbee772addabb57d02add89bfb78ec4d91357644d8dd83636c6d5db1b22760c89b1c6f6c6c89e3b226451bd9136378ed8db1ab762ec89fdb22644aed913637f6d8e69b576aed91b53646c8d5db26836d4db1b23c76c8f261fbc9792f1de4b6487ed91b267f6c9a0dfdbfb56fa0d5cb647f6d91e4b43686d91913226c8d0d923c9644c9341b576aed95b53656cad5db2d856d4dadb2bd46cb615e3bc7d06f51e436578ed95b2c096cb615fdbfbd07025fe3657f6d9741b3766ed95913226cacdd91d85644c8f41b646c8d95e4b656cad91b2e83792f295bb576b4dddb535a6eed5dabab76d4da9bbc3f6ef125e3bc78930fde237778eddd5bd2b63cdddfdb1e892d8db1b77644c89bbb636c7125913226eed91b239f792de5cfb646c8ddde4b776eed95b2b8bd06de1c5b656caddec2b77⟩,
⟨90,6,[w 41,w 159,w 0,w 1,w 7,w 4,w 2],hints 0x1dcb57772d5d913636c6c89b1b22644d8dabb646c8db1b23c9792d91a1b22648c91abb656cadadb2bf67eed959bb22646c8db23656caf29dcb57772d5d89b13644d8d91363792d91e4b647f8d9604b6563cd69abb1e6eec798f3776c6c898f322640c81a0b1e63ec7d9ab1e6eec798f377⟩,
⟨90,7,[w 41,w 0,w 1,w 7,w 71,w 4,w 2],hints 0x626ee589bbe6aed5ddf3b96bac4dabb13d04addb53fb6aed5cfabf67ecfed89b137f6fd9e3ab7626c4d91357644d8ddcb636c6d5db1b22772c89b1b13626c89df322644c4d9136377cd8d912b7644de9fdb7a6f4aedbd3227f6c8aadb576aed921a3646c8d5db26858690d9b233b676f2589b13792ced8ab64626c55b26806c9a15fdbfb56fa1585b647f6d91e4b43686d91913226c8d0d923c9644c9342b576aed95dcb656cad5db2da3772ee9b2b2d65b68d89b13d0acb58a365626c51b2c096cb68dfdbfbd0b025fe3657f6d9742b3766ed95913226cacdd91da3644c8f42b646c8d95e4b656cad91b2e85792f298f35763d125dcb5a892d5dabb1e772c78f6c3f87ec7989b1e63d0fd8f2b8626c4e80d326eec79fdb1e892d8db1b1e644c898f36363d1259132263cd9190341792c81a0b64682c79e4b1e63cd958fb35d0ac7d9ab6566ac7ad1b1e⟩,
⟨90,6,[w 60,w 41,w 0,w 1,w 3,w 4,w 2],hints 0x189b576bac4db53576d4d5d89bbe626f1dabb646c8db19db1362ac55b23fbc52d91abb656cadad96b13628c51b2bfb7f8d95b23656caf29abb6a6aedaa1fb13788c4d8f31e6c8f25b23c96cb165b2c4a644d8db1b22626c899136362ec8991363644d0d92324644cdd91b23644d8db1b22⟩,
⟨90,7,[w 41,w 0,w 1,w 7,w 3,w 9,w 4,w 2],hints 0x3136aed75d835777cc4db53576d4d5d89bfb626add5c3fb7f6add913636c6c8989b22644d8d911f7578c898bb22644d8dabb646c8db19db1362ac55b23c9792d91b23fb9d8d91a1b22648c91abb656cadad96b13628c51b2d46aecd95b2bfb7f8d959bb22646c8db23656caf29abb6a6aeda8f7b13892c4d67449892ae18f31e6c6c89b1b226c8f25b23c96cb165b2c4a⟩,
⟨90,6,[w 336,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x626d5daeb136d2d5dbbb57626fed89b77644d8db1b22626c899136362ec89913636aed91b23ef676c4d8ab156c8dddbcb64686c89923246aed95b2bb165ac4d8a3146cadddbc36566ec8991b236c8d95b2bca6aeda9abbb587ec4de23136eefed8f31e6c6c89b1b226c8f25b23c96cb165b2c4a⟩,
⟨90,7,[w 77,w 41,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x3ab760c4df73b0772ee589bfb626add913636c6c8989b22644d8d8bb22644d8dd83646c8fbd9db1362ac55b23fbad6d91a1b22648c91e63656caec596b13628c51b2bfb7f8d959bb22646c8db23656caf2a1a3b076aed4f8313892c4d8f31e6c6c89b1b226c8f25b23c96cb165b2c4a6aed5ddf31356efed5c3fb6c6c89b1b226c8f25b23c96cb5d9b2d46571124fcc49⟩,
⟨90,8,[w 41,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x3f4c4dd8313ab6ef9abb57ab6ef9d835d3f0c4dabb1356eae1b536aab6fedabb57ab6fedb536a56e7d9abb57570ae189b1356efeddf3be570fed89b1356e7d1df3c7578c89abb22ab6d8dd8363ab6d8dabb633d0c89d8322578d8d89b133c2c89df322578c8989b223bad8ddf36356ed8d5e317a8ac89fdb22570c895c32256ed8dfdb63aecc2dabb57aecd91b5364aecd91abb64aed5d9b536caecd919db3baecf2589b13aecf259db15aecd9189b15aecd92bb364aed5d9fdbfbaecc2abb30aaecd91fdb64aecf25a1b43aecd9191322aecd91a1b24aecf2591324aed5d9abb57aecd95b5365aecd95abb65aed519b536baecd9596b2daed51989b13aed5d996b14aecd9589b14aecd9604b65aed519fdbfbaed5da04bfcaecd95fdb65aed5d99bb37aecd9591322aecd959bb23aed51991323aed5d9b2364aecd95e4b65aecd95b2365aed5d9e4bca5707cdabb57ab7125b536aab7125abb57570ae1b536a5707c61fc3f57112589b135711261fbc4570ae189b136117fd8431eaed125fdb1e56f125b1b63a8ac1191322a8ac11b1b63a8b12591322aed125b2364aed5d9e4bc9aed5d9b2364aed125e4bc9aed125b2b65aed166bb459aed165b2b65aed126a344a⟩,
⟨90,7,[w 451,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x1d83576bad75abbb06aeed61fbbe788f11b53576b4d69bbbbe784dddfdb776eefed913b06aec8989322644ef98cb2263ac89913fb6aed91b236c6c8f25e4b64792d91b23c96c8dddbcb64686c89923246aed95b2b6b6caef9dfb658b2d95b2c4a6cadddbc36566ec8991b236c8d95b2bca6aeec1abbb08deef989b13bb5125bbbfb63cc79b1b226c8f25b23c96cb289b2b05⟩,
⟨90,7,[w 205,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x56eec1d83be6aed5ddf3b06baaddabb5d56eda9b53776aed5dbbb6a6b4addabb5a6eefcdbbbfb77cef9fdbf3784ddddf377644d5d91363760d8db1b576c6c89d83226c71bd8832277cc899146f644d8ddf3636c6ddd8bb227f6c8991377644d8dfdb639a6d5dabb646d4d91b23576c9aa9b536c6c8ef9b23c97e6f25e4bbe792d91f9b646c8e7db26aa6eedde6939f6f2d91bbb64792d0da1b64644c89b2343648f2591324d54d5dabb656d4d95b2b576cb8c5b536b6caf41b2e3177cefb553d077ed95df3656cae2db2e316eeddf5538b6f0d95bbb65d54cdd9bb65644c89b2b376478c591323d54d91b2365792d95b2b646cbaa9e4bca56ed5dabc49760ec224b576aeaddd83b5d610fe1fc4977cefa24c3f627a65df313892dddbbd767f6feeffb7763d125fdb1e892d8db1b04644c89823636c712591322892d91b26aa792f27553646c9125e4bc9892d95b2c59d551662cb656cb12718c4a⟩,
⟨90,7,[w 0,w 1,w 7,w 137,w 3,w 23,w 4,w 2],hints 0x3b06aef11abc346aeed5abc3f788da9abb5a6b4ddde23c76ef1255c3777d8d5df63577ecf134cc49d311258f31e644d8db1b226c6c8991363632c89913636c6c89913636c6c89913636aed91b236c6c8f25e4b646c91255cb646c8dddbcb646c96195cb64686c89923246aed95b2b6b6caf11e2b656cb126253656cadddbc3656cb33ac336566ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 7,w 137,w 3,w 5,w 4,w 2],hints 0xaddd83b077cd5dabbbe760d755bb576bb341abb57892ec1d84496aed5d5bbb076b3421fc3f892ef9df44987ef10ff3be788addb536a6eed5dabb776d4d695bb576b4ddd5bb77934ef9df49a56ef0a682b73e8dde24b776ef341bbcd08931255bbec7d8c25abb57612fb1f62b76aed5ebbab7627289df3139a0adcfeb08893125844d061134224c49ae72698f4a26eec7991357644d8dd83636c6d5db1b22760c89b1c6f6c6c89df3226451bd9136377cd8ec14c0632c8a24b226c6dddb1b22b02c8991377644d8d5bb636c6addb1b223f8c89912bb644d8e9c3639a6d5dabb646d4d91b23576c95fdb536c6c8ef9b23c987ef25e4bbe792d921fb647935fde4b64892d91b257f6c8f2624bc96c8e7db257f6eedde6939f6f2d91bbb646c95b9b257f9452895bd7f572d9251364792d0da1b64644c89b2343648f2591324afed5dabb656d4d95b2b576cb305b536b6caf41b2cc177cefabfbd077ed95df365aff1662cb65892d95b2c596cb30624c4a6cae2db2cc16eeddebfb8b6f0d95bbb656cb289b2cc1adcc16bfca2944d96b7365afecdd9bb65644c89b2b3764730591323afed91b2365792d95b2b646cb5fde4bca⟩
]
def nb16 : Array Node := #[
⟨90,7,[w 0,w 1,w 450,w 7,w 3,w 5,w 4,w 2],hints 0x1d83576bad75abbb06aeed61fbbe788f118f3576d4c7988b1e63cf09fdb1e63cfedabb7a6aeec1bd3be8dede9ba37a63cde98f3fb6aeda9abb6a626c4e37bbece91258f3fb63cddd913226aed91b236c6c8f25e4b64792d91b23c9682c7990320742d91b237c792d91b23c96aed95b2b6b6caef9dfb658b2d95b2c4a66ac798fb1f718d95b2b7b944d95b2b056c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 337,w 4,w 2],hints 0x934ec1d83be6aed5ddf3b06baaddabb5d56ed5dabc496d4daa24b576aeaddb536aaf10fd89c4977cc4e24c3f789619df3c463cda98f3fb6aed5dfdb6a6d4c79abb1e934fd988b1e77cc798f3f663d269df3c77f75d9fdb1e892c798f5ff63cfee24b77644d5d91363760d8db1b576c6c89d83226c71bdb1b2277cc899146f644d8ddf3636f4c118cb22892c8991304644dea24b7a6c6c798f3227f6c899131e644d8dfdb63a5ad5dabb646d4d91b23576c9ab1b536c6c8ef9b23c97ecf25e4bbe792d91fb364793ab1e4b64892d91b26ac6c8f2624bc96c8d05a0eac63cc7a96341640d918f320792d0da1b64644c89b2343648f2591324d58d5dabb656d4d95b2b576cb901b536b6caf41b2e4077cefb563d077ed95df365d591662cb65892d95b2c596cb90224c4a6cacd59ae4063cc7b5633563ed958f31fd58cdd9bb65644c89b2b3764790191323d58d91b2365792d95b2b646cbab1e4bca⟩,
⟨90,8,[w 338,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x1269d83b077cd5dabbbe760d755bb576bb4adabb57892ec1d84496aed5d5bbb076b4ae1fc3f892ef9df44987ef124d3be788c79b531e7f6d5dabbfb6d4da98f35763d2695bb1163d2698f49a77cef9fdab77f6c7a24b1e63d4ad8f3fb892fed91357644d8dd83636c6d5db1b22760c89b1c6f6c6c89df3226451bd9136377cd8f35520632c8a24b226c6c798f3227f6c899131e644d8dfdb63a5ad5dabb646d4d91b23576c95cdb536c6c8ef9b23c987ef25e4bbe792d921fb647935cde4b64892d91b25736c8f2624bc96c8d05a0d7363cc7a96341640d918f320792d0da1b64644c89b2343648f2591324ae6d5dabb656d4d95b2b576cb485b536b6caf41b2d2177cefab9bd077ed95df365ae71662cb65892d95b2c596cb48624c4a6cacd59ad2163cc7ab9b3563ed958f31fae6cdd9bb65644c89b2b3764748591323ae6d91b2365792d95b2b646cb5cde4bca56eda9b53096aed5d84b6a6d5269abb57c0126989ca277cc4e95c9a402c2224c496114ad8452b893126bfc9a6ef2898f31e400de9bd49a644c895db7a6f5269913229455ce515736c8d92b9c9a573289b2364ae748582ca26cad96515739455cdb2b65⟩,
⟨90,7,[w 645,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x189b576bac4dabbb06aeed589bbe626f118f3576b4c7989b1e63cf09fdb1e63cfedabb7a6aeec189bbe626de9ba37a63cde98f3fb6aed91b23ed676c4d8ab15792d91b23c9682c7990320742d91b237c6aed95b2bb165ac4d8a3148b2d95b2c4a66ac798fb1f718d95b2b7b6c8d95b2bca6aeec1abb6a626ef989bbebc91258f3fb63cddd913226c8f25b23c96cb289b2b05⟩,
⟨90,6,[w 372,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x1d8357788d5d8f3576b4c79bbb1e63cddd913636c6c89b1b22644d8d8f322644d8dabb646c8db1b23c9792d91a0b1e640c81a1b22648c91abb656cadadb2bc478ad959ab1e63ec7d9bb22646c8db23656caf2a1a35776ad5d89b1363cddd8f377644c6591363892d9284b64892d9625365⟩,
⟨90,7,[w 200,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x626ec189bbe6aed5ddf3b06bac4dabb1363cfb18f3fb6aed5dfdbec6b4c79abb1e572c4d89b1e77cc798f31363cadddf3c7644d5d91363760d8db1b576c6c89d83226c6c4d89b2277cc8991313644d8ddf3636c6c798f3227f6c899131e644d8dfdb63ab6d5dabb647d8d91b23576c9aadf63ed6c8ced9dbc9626c4de4b3b62ad9189b156c8d05a0eab63cc7a71b41640d918f320792d0da1b64644c89b2343648f2591324d56d5dabb65760d95b2b576cb8d1d83b16cacb596e34626c4f55b2d628d9589b146cacd59ae3463cc7b55b3563ed958f31fd56cdd9bb65644c89b2b376478d191323d56d91b2365792d95b2b646cbaade4bcad68d5dabc49760ec224b576afa81d836a59cc4d89c4977cefa24b13626811df3c4892c798f5767f6feeffb1e63d125fdb77892c89913046f4c6582322645125bd37a892d91b26ab792f2755b646c9125e4bc9892d95b2c59d571662cb656cb1271a44a⟩,
⟨90,7,[w 159,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x760d5dd83576aeec1abbb590cfcdfb3f663cd5dad31e6eec798f3773eac798f449644d8db1b226c6c8991363632c898f322644d8dabb646c8db1b23c9792d91e4b646c8f25a0b1e640c81a1b22648c91abb656cadadb2bf37e8d962cb656cb1299ab1e63ec7d9bb22646c8db23656caf29d8357760d5d89b13892c2224a0463cddd8f377644d8d91363792d91e4b6460ad9651365⟩,
⟨90,6,[w 0,w 1,w 7,w 3,w 339,w 4,w 2],hints 0x760d5de23576d4d5ddab57626c4dfb3c463cd5dad31e7ecc798f3c46eec798f449644d8db1b226c6c8991363632c899136363cc89913636aed91b23ef6c8f25e4b646c912684b64682c7990320686c89923246aed95b2bb16caf11e2b656cb1262536566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 7,w 71,w 3,w 23,w 4,w 2],hints 0x3b06aef11abc346aeed5abb13626c79abb5a7ecc798f3c4570c798f4496d4d5dfb3c47ecf110244940f125bbb1e644d8db1b226c6c8991363632c899136363cc8991363644de9bd3226aed91b24366c8f25e4b646c91255cb64682c79903206c961985b64686c89923246aed95b2bb16caf11e2b656cb1262536566ac798fb1f6cb33ac336566ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 7,w 71,w 3,w 5,w 4,w 2],hints 0xc4dd831377cd5dabbbe760d7589b57627385abb57892ec1d84496aed5d84bb076b38589b13892ef9df449626c4d043be788c795bb1e612d5dabb09612d695cb13626c79df31e63cc4d8f2b777cefa70ab73ecc7a24b1e63d3858f4e1893126bcab76d5289abb5740cfcdf9c9a626c4e4d3f37e6add89b139c2add02b08893125844e161138624c49ae8c25bbca263cc7991357644d8dd83636c6d5db1b22760c89b1b13626c89df322644c4d9136377cd8ed04d7632c8a24b226c6c798f322b2ec899131e644d8d5bb63644add9137a406de9bd2bb6f4c895bb22612d5dabb64868d91b23576c96561a4366c8ced9dbc9626c4de4b3b62ad9189b15793655e4b64892d91b25956c8f2624bc96c8d05a0d9563cc7a71b41640d918f3206c95c1b25959452895bd95616d9251364792d0da1b64644c89b2343648f2591324b2ad5dabb65760d95b2b576cb361d83b16cacb596cd8626c4ecab2d628d9589b14b2b1662cb65892d95b2c596cb36224c4a6cacd59acd863cc7acab3563ed958f31f6cb289b2cd8ae0c16caca2944d96b8365b2acdd9bb65644c89b2b3764736191323b2ad91b2365792d95b2b646cb655e4bca⟩,
⟨90,7,[w 0,w 1,w 7,w 328,w 3,w 23,w 4,w 2],hints 0xec1abbc46af0d1abbb56af0fde236a6aed69ad377788f1dbbb77892ae642b5790ad5ead3c4d331258f31e644d8db1b226c6c89913636c6c89913636c6c89913636c6c89913636aed91b236c6c8f25e4b646c91266a3646c8dddbcb646c961ac3b64686c89923246aed95b2b6b6caf11e2b656cb126253656cadddbc3656cb33ac336566ec8991b236c8d95b2bca⟩,
⟨90,7,[w 264,w 0,w 1,w 7,w 3,w 23,w 4,w 2],hints 0x3b06aef11abc346aeed5abc3f788c79abb6a63cfd98f31e7892218f449644d8db1b226c6c89913636c6c899136363cc89913636aed91b236c6c8f25e4b646c912697364682c7990320686c89923246aed95b2b6b6caf11e2b656cb1262536566ac798fb1f66ec8991b236c8d95b2bca6d4d5db53577ecf11fb3c4d45125bbb1e6f4c89bd322b0cd918636499cd96c3365⟩,
⟨90,5,[w 60,w 0,w 1,w 73,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f3776aed91b236c676c4d8ab15682c79903206aed95b2b6b65ac4d8a31466ac798fb1f6c8d95b2bca644d8db1b22626c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 60,w 0,w 1,w 3,w 39,w 4,w 2],hints 0x189b576bac4e1a35787ec4d8f3576b4c7989b1e63cddd8f449418c79abb646c8db19db1362ac55b2449c56d91a0b1e640c81abb656cadad96b13628c51b2c49894d959ab1e63ec7db23656caf29913636c6c8989b22644d8d8232263cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 0,w 1,w 7,w 39,w 73,w 4,w 2],hints 0x189b576bac4d8f3576b4c7989b1e63cdde1d35788cc4e24b1e644d8db1b22626c899136363cc89913636448330a3226aed91b236c676c4d8ab15682c79903206c8ae30ab64686c89923246aed95b2b6b65ac4d8a31466ac798fb1f6caae709b6566ec8991b236c8d95b2bca⟩,
⟨90,6,[w 131,w 0,w 1,w 7,w 39,w 4,w 2],hints 0x189b576bac4e1a35787ec4d913636c6c8989b22644d8d91449c74c89abb646c8db19db1362ac55b2449c7ad91a1b22648c91abb656cadad96b13628c51b2c49894d959bb22646c8db23656caf298f3576b4c7989b1e63cddf09b1e644c799136363cd059032063ccd58fb1f⟩,
⟨90,6,[w 69,w 0,w 1,w 7,w 3,w 39,w 2],hints 0x862d5d8f3576b4c798f43f88cc79913636c6c899143f886c898f322644d8dabb646c8db1b243f882d91a0b1e640c81a1b22648c91abb656cadadb2c3f880d959ab1e63ec7d9bb22646c8db23656caf2989b576bac4e24b1363cc4d8f377644c4d91363626ced8ab15626cb58a314⟩,
⟨90,6,[w 67,w 0,w 1,w 7,w 3,w 39,w 4],hints 0x862c4d89b1e63cddd8f434874c7989b22644d8d91434870c898f322644d8d9db1362ac55b243486cd91a0b1e640c81a1b22648c9196b13628c51b2c3486ad959ab1e63ec7d9bb22646c8db23656caf29abb136bac4e24b576aec79ad31e6c6c89b1b226c8d5db236c6cad5db2b6b⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 39,w 4,w 2],hints 0x626ed589bc46aed5de23b56bac4dabb13d648461a4496aed5f5721087f12589b1363cda98f3776aed5dbbb6a6b4c79abb1e6eec4d89b1e788c798f31363cddde237763cae18f20f893125072b8570c7a24b1e644d5d9136376ad8db1b576c6c89dab226c6c4d89b22788c8991313644d8de2363644c119120d893126f4b04608c8a24b226c6c798f3227f6c899131e644d8dfdb639d6d5dabb646d4d91b23576c9a69b536c6c8ced9dbc9626c4de4b3b62ad9189b156c9a69b269a8931267769a946d9224b646c8d05a0e9a63cc7a76341640d918f320792d0da1b64644c89b2343648f2591324d34d5dabb656d4d95b2b576cb7a9b536b6cacb596dea626c4f4d32d628d9589b146cb165b2dea8931274d459894d9624b656cacd59adea63cc7b4d33563ed958f31fd34cdd9bb65644c89b2b376477a991323d34d91b2365792d95b2b646cba69e4bca⟩,
⟨90,6,[w 60,w 0,w 1,w 3,w 23,w 4,w 2],hints 0x1d8357788d5e1a35776ad5d89b1363cd5dad31e6eec798f3776eec798f3776aed91b236c6c8f25e4b646c912715364682c79903206aed95b2b6b6caf11e2b656cb1262536566ac798fb1f6c8d95b2bca644d8db1b226c6c8991363632c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 131,w 0,w 1,w 7,w 23,w 4,w 2],hints 0x1d8357788d5e1a35776ad5d89b13644d8db1b226c6c8991363632c89913636aed91b236c6c8f25e4b646c91271e364686c89923246aed95b2b6b6caf11e2b656cb1262536566ec8991b236c8d95b2bca63cd5dad31e6eec798f3776eec798f377644c799136363cd059032063ccd58fb1f⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 39,w 23,w 4,w 2],hints 0xec1abbc46ae845abbb5626c4e1a357a6af1224c4963cd5dad31e6eec798f3776eec798f37763c8515cb1e644d8db1b226c6c8991363632c899136364484e66b2263cc89913636aed91b236c6c8f25e4b646c9a6a76b646c961ac3b64682c7990320686c89923246aed95b2b6b6caf11e2b656cb7ab4d3656cb33ac336566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,6,[w 67,w 0,w 1,w 7,w 3,w 9,w 4],hints 0x1e2313626c798f37763cfedfdb1e626c89913636450d21c32263cc8991363676c4d8ab156c8f25e4b64682c7990320686c899232465ac4d8a3146cb0d21ab6566ac798fb1f66ec8991b236c8d95b2bca6aec4daeb136aeed624b576aec79ad31e6c6c89b1b226c8d5db236c6cad5db2b6b⟩,
⟨90,7,[w 67,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x189c34626f1275bc47890d1e231342cc4d8f48563cdde1a3776ef215bbb1e868c79bbb13626c79e231e63cc4d8f377788ddd9146d644d8e1a3636c71b5b1b22868c89b1b13626c89e2322644c4d91363788d8db1b1e63cc89fdb22644c79913637f6d8e75c5d8bad921a3646c9175b26b28690d9b233b676f2589b13792ced8ab64626c55b2341683ac98f31ead6d059036463cc81e4b43686d91913226c8d0d923c9644c935944c898d961a3656cb131b2e5c8690d5b2b2d65b97189b13d64cb58a365626c51b2b3566b9718f31ed64cd58fb6563cc7f5933766ed95913226cacdd91e5c644c8f593646c8d95e4b656cad91b2eb2792f2b4d2116af1261a357d62f11e2449626c4e24bc4789a8589b13892dddbbab863cc795c3776ef1258f31e892d8db1d62644c8a823636c712591322892d91b26b2ad95ef593646c912759449892d95b2c59d6512a2cb656cb1272e449⟩,
⟨90,6,[w 67,w 0,w 1,w 7,w 3,w 23,w 9],hints 0x189bc4868c4d8f3c478ec7989b1e63cddd913c478cc898cb22644d8d8f322644d8db23c9792d919db1362ac55a0b1e640c81a1b22648c91b2bc478ad9596b13628c519ab1e63ec7d9bb22646c8db23656caf29abbb0788d5daeb136aec79ad31e6c6c89b1b226c8d5db236c6cad5db2b6b⟩,
⟨90,7,[w 67,w 0,w 1,w 7,w 3,w 23,w 4,w 2],hints 0x434788f110c43386884589b1363cdddbbb1e6eec798f3776eec798f377644d8db1b226c6c8991363632c899136363cc89913638bad91b24366c8f25e4b646c9acab6b64682c7990320686c8992324898d95b2c356caf11e2b656cb9735936566ac798fb1f66ec8991b236c8d95b2bca6aed5de2684788c2224c496eec79bbb1e6c6c89b1b226c8c2db25866cb619b2cce⟩,
⟨90,6,[w 0,w 1,w 3,w 23,w 9,w 140,w 2],hints 0x644d8db1b2275ad5de2322626d5daeb13644c6591363626f1a24b1363cd5dad31e644c799136363cf19bf31e626c798f3776aed91b236c686c89923246c8f25b3b64676c4d8ab15682c79903206aed95b2b6b66ec8991b236caf1b53b6565ac4d8a31466ac798fb1f6c8d95b2bca⟩,
⟨90,6,[w 60,w 0,w 1,w 3,w 23,w 9,w 2],hints 0x760d5d89b576bac4d89bc4892c4d8f3576b4c798f3c478ec7989b1e63cdddabb646c8db1b23c9792d919db1362ac55a0b1e640c81abb656cadadb2bc478ad9596b13628c519ab1e63ec7db23656caf29913636c6c89e3322632c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 23,w 9,w 2],hints 0x34249a760f11abb5762686189c496aed5e24ceb6bac4dabb13626c2189c49788f1224b08892c4de231363cda98f3776aed5dbbb6a6b4c79abb1e63cfd98f3fb788f11fdbf678ec79e231e6eec4d89b1e892c798f31363cdde24b77644d5d913639d6d8db1b576c6c88f4b22644aed9121b788f110d2bb78cc89e23226c6c4d8cb22892c8991313644d8e24b636c6c798f3227f6c899131e644d8dfdb639d6d5dabb646d4d91b23576c9a1db536c6c8f11b23c97ecf25e4bc4792d91fb3646c8ced9de87626c4e76b3b62ad9189b156c8d05a0e8763cc7a76341640d918f320792d0da1b64644c89b2343648f2591324d0ed5dabb656d4d95b2b576cb6f5b536b6caf4db2dbd788f1343bd378ad95e23656cacb596dbd626c4f43b2d628d9589b146cacd59adbd63cc7b43b3563ed958f31fd0ecdd9bb65644c89b2b376476f591323d0ed91b2365792d95b2b646cba1de4bca⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 23,w 9,w 4,w 2],hints 0x49a6af3add8357788f110b357892d5d89b13d4312624e9a63cd5dad31e6eec798f37763cfedfdb1e6eec798f377644d8db1b226c6c899136364484d5e322632c899136363cc89913636aed91b236c6c8f25e4b646c8f25e4b646c9126dcb64682c7990320686c89923246aed95b2b6b6cb6f743b656cb33ac33656cb1262536566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 77,w 0,w 1,w 7,w 3,w 23,w 2],hints 0x6270d189c49760ec224c3476ac4dd831363cfb18f377760dddbbbec6eec79d831e6eec4d89b1e892c798f31363cdde24b776451b591363760d8db1c6d6c6c89d83226c6c4d8cb22892c8991313644d8e24b636c6c798f3227f6c899131e644d8dfdb639d6ec1d83647d8d91b23b06c9a11f63ed6c8ced9de84626c4eb6b3b62ad9189b156c8d05a0e8463cc7ab5b41640d918f320792d0da1b64644c89b2343648f2591324d08f31e6365760d95b2bcc6cb639d83b16cacb596d8e626c4f4232d628d9589b146cacd59ad8e63cc7b4233563ed958f31fd08cdd9bb65644c89b2b3764763991323d08d91b2365792d95b2b646cba11e4bcad0f269abbc4760d5e83d6a87ef1189b13788dddbbbf663cc79fb3776eef118f31e788d8db1c9a644c895db636c6f11913227ecd91b23c4792f25e23646c8fd9e4bc9788d95b2bd3d08f15e9b656caf12c73c4⟩,
⟨90,8,[w 0,w 1,w 7,w 3,w 23,w 4,w 2],hints 0x934879d83b09d6f11abb579d6f11d83c443a871abb5743285e1a4349d7125abb579d71261a3b542a849abb576115e184313b0d125e2313572c79b531e9d6dddabb579d6dddb535a410c79abb1e572dddfb377934c79e231e934c79fb31e3fcddde2377572ddd5c377416c7a24b1e572c795c31e414dde24b77578c89abb229d6d8dd83639d6d8dabb633d4c89d8322578d8d5e363934c89e2322934c895e32299ad8de236399ad8d82319934c8a24b2299ac898232299ad8e24b63578d8d8f31eb12c89fdb22572c898f3223b6d8dfdb63b0cc2dabb57b0cd91b5364b0cd91abb64b0d619b536cb0cd91e2364b0cf25fb3c9b0cf25e23c9b0cd91fb364aded92b7b64b0d61a24c49b0cc32c34a3b0cd9224b64b0cd91a0b41b0d6198f31eb0cc29a0b20b0cd918f320b0cf25a1b43b0cd9191322b0cd91a1b24b0cf2591324b0d619abb57b0cd95b5365b0cd95abb65b0d339b536bb0cd95e9b65b0d339e23c4b0d619e9bc5b0cd95e2365b0cd962cb65adf33a24c49b0d61a2cc4aaded9624b65b0cd959ab35b0d3398f31eb0d6199ab1fb0cd958f31fb0d6199bb37b0cd9591322b0cd959bb23b0d33991323b0d619b2364b0cd95e4b65b0cd95b2365b0d619e4bca⟩
]
def nb17 : Array Node := #[
⟨90,7,[w 0,w 1,w 7,w 3,w 39,w 32,w 4,w 2],hints 0xc4ddf3be626d5daba10626f12b4bb587ec4e24c4963cdddbbb1e626c798f37763cdddbbb1e63cadd5cb1e644d8db1b22626c8991363644d8db1b226454da6f32263cc899136376ad91b23ef676c4d8ab15792d91b23c96c969ed4364682c7990320686c899232479cd95b2bb665ac4d8a314d34d95b2dea6cb37ed3b6566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,6,[w 0,w 1,w 7,w 3,w 32,w 9,w 179],hints 0x77cc4dabb136baed5e235d626c798f2b763ced5dcb1e63cd7593b1e626c8991309644ed5dbb22644d8db1b2263cc8991363676c4d8ab156c8f25e4b646bad91b23c9682c7990320686c899232465ac4d8a3146caed5db3656bad95b2c4a66ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 32,w 4,w 179,w 2],hints 0x3b5d0ced5843b587eed510b136270d1daeae8930fe24bc463cdddbbb1e572c798f2b76eec798f37763cdddbbb1e644d8db1b22b6ec89913096c6c8991363644d8db1b2263cc899136376ad91b23ef618d91b25a76c8f25e4b64792d91b23c9682c7990320686c899232479cd95b2bb6b4ed95b2cdf6cb0fe203658b2d95b2c4a66ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 214,w 0,w 1,w 7,w 3,w 32,w 4,w 2],hints 0xc4ddf3be6270d1dac3e892c4d8f3776eec7989b1e63cddd8f3776eec79913636c6c8989b22644d8d913636c6c898f322644d8ddab646c8fbd9db1362ac55e4b646c8f25a0b1e640c81a1b22648c91e73656caed996b13628c522cb656cb1299ab1e63ec7d9bb22646c8db23656caf2a753b587ec4f4d4496eec79bbb1e6c6c89b1b226c8f25b23c96cb69db2cdf⟩,
⟨90,7,[w 69,w 0,w 1,w 7,w 3,w 4,w 2],hints 0x2b53b576b0fdabb5787eed5dad6a6aed5d8f36a63cdddabb576eeda9ad31e6aec79bbc866eec7a1fb1e63d2198f37787eddd91357644d8ddab636c6d5db1b2276ac89b1c6f6c6c8a1fb226451bd9136387ed8db1b1e63cc89fdb22644c79913637f6d8eb53576aed91b53646c8d5db26ae6d4db1b24616c8f261fbc9793185e4b6487ed91b2341683ab98f31ea6ed059036463cc81e4b43686d91913226c8d0d923c9644c93573576aed95b53656cad5db2e4f6d4dadb2c526cb93e1fc3fd5d14a2036587ed95b2b3566b93d8f31ed5ccd58fb6563cc7f5733766ed95913226cacdd91e4f644c8f573646c8d95e4b656cad91b2eae792f2b5abb576b125abb57892ed5daea16aed5f4d2106271261fb13892c798f2b86eeddd5c31e63d125bbb77892c89915596c6d8e7fb22645125b1b63892f25e4eae6c8d93573c9793125b236489393e254596cad962ceae8b3125b2b65⟩,
⟨90,6,[w 69,w 0,w 1,w 7,w 3,w 32,w 9],hints 0x1abbb587ed5d8f3b5772c798f3576b4c79913b576ec89913636c6c898f322644d8db23c9792d91abb646c8db1a0b1e640c81a1b22648c91b2bb576cd95abb656cadad9ab1e63ec7d9bb22646c8db23656caf2989bbe76ac4daeb1363cc4d8f377644c4d91363626ced8ab15626cb58a314⟩,
⟨90,7,[w 69,w 0,w 1,w 7,w 3,w 32,w 4,w 2],hints 0x3b587eed512b576af0fa1fa1063cdddbbb1e6eec798f37763cdddbbb1e644d8db1b226c6c8991363644d8db1b2263cc899136376ad91b23ef6c8f25e4b64792d91b23c9682c7990320686c899232479cd95b2bb66cb0fe20365d5cd95b2e4f66ac798fb1f66ec8991b236c8d95b2bca76ba19dab08626c4e24c4963cddd8f377644d8d91363792d91e4b649bed96d3b65⟩,
⟨90,6,[w 0,w 1,w 3,w 32,w 9,w 4,w 140],hints 0x644c4d9136376ac89d6b136c6c89b1b226aec4daeb136aeede24b57644c7991363626c798f37763cedd9431e63cd5dad31e686c8992324676c4d8ab156c8f25e4b646aed91b236c682c799032066ec8991b2365ac4d8a3146caedddc3656aed95b2b6b66ac798fb1f6c8d95b2bca⟩,
⟨90,6,[w 60,w 0,w 1,w 3,w 32,w 9,w 4],hints 0x77cc4dabb136bac4dabbb5892d5d89b1e63cddd8f3b5772c798f3576b4c799db1362ac55b23c9792d91abb646c8db1a0b1e640c8196b13628c51b2bb576cd95abb656cadad9ab1e63ec7db23656caf2989b22644d8ddbb22644d8db1b2263cc8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 32,w 9,w 4],hints 0x34330977ced589b136ae895abc49626c4e24a216bad5d89b136aec21abc4976aed624b08892d5ddab576eec4d89b1e56ec798f31363cddd5bb7763cfb98f3fb76aed5fdbee772c79dab1e63cda98f3776aed5dbbb6a6b4c79abb1e6c6c4d89b223c4c8991313644d8e9c363644aed9122876aed513abb76ec89dab22644d5d91363892d8db1b576c6c8a24b226c6c798f3227f6c899131e644d8dfdb636c8ced9dbc9626c4de4b3b62ad9189b156c8ed5b23c97dcf25e4bb5792d91f7364792d5dabb646d4d91b23576c8f25b536c6c8d05a0e8963cc7a76341640d918f320792d0da1b64644c89b2343648f25913246cacb596dc1626c4f44b2d628d9589b146caf39b2dc176aed744bce76cd95dab65d12d5dabb656d4d95b2b576cb705b536b6cacd59adc163cc7b44b3563ed958f31fd12cdd9bb65644c89b2b3764770591323d12d91b2365792d95b2b646cba25e4bca⟩,
⟨90,8,[w 0,w 1,w 7,w 3,w 32,w 4,w 2],hints 0x612c4ddab13612ef984bbe612ef9dabbe612c4d14b136115e984357b4f125dab5744c8921fc3f44712589b134451261fbc444084989b13612c79f731e612ddddab77612dddf7377612c79dab1e572ddd89b1356ec79df31e572c7989b1e56eddddf377572c795c31e56edde24b77572ddd5c37756ec7a24b1e612c895e322612d8ddab63612d8d84b639bcc89dab22578d8d89b133c6c89df322578c8989b22a70d8ddf3639bcc8982322612d8e24b639bcd8d823639bcc8a24b2256ed8d8f31eb52c89fdb22572c898f32256ed8dfdb63b4ec25dabb5b4ed91f7364b4ed91dab64b4f69df73efb4ed919db3bb4ef2589b13b4ef259db15b4ed9189b15ae2f26b8bc9b4ed9224b64b4ed92d3b64b4ef2624bc9b4ed91a0b41b4f69d8f31eb4ec29a0b20b4ed918f320b4ef25a1b43b4ed9191322b4ed91a1b24b4ef2591324b4f69de73ceb4ed95dab65b4ed95e7365b4f37ddabb6b4ed9596b2db4f37d89b13b4f69d96b14b4ed9589b14b4f69e2cc59ae2d9624b65b4ed962cb65ae337e24c4ab4ed959ab35b4f37d8f31eb4f69d9ab1fb4ed958f31fb4f69d9bb37b4ed9591322b4ed959bb23b4f37d91323b4f69db2364b4ed95e4b65b4ed95b2365b4f69de4bca⟩,
⟨90,5,[w 0,w 1,w 73,w 4,w 140,w 2],hints 0x644d8db1b22626d5daeb13644c4d9136363cd5dad31e644c7991363626c798f3776aed91b236c686c8992324676c4d8ab15682c79903206aed95b2b6b66ec8991b2365ac4d8a31466ac798fb1f6c8d95b2bca⟩,
⟨90,6,[w 0,w 1,w 3,w 39,w 4,w 140,w 2],hints 0x1913636c6c8989b576bac4d91313644d8e1c357c50c8a21b1363cd5dad31e644c7991363626c798f37763d12515b1e6aed91b236c686c8992324676c4d8ab156c912704364682c79903206aed95b2b6b66ec8991b2365ac4d8a3146cb1262536566ac798fb1f6c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 3,w 5,w 9,w 4,w 140,w 2],hints 0x3226c6d8d913136aed7591313644d8e1c357c6cc8a21b136af125aba27644c659169762712589a1ac0f12624a2c63cd5dad31e644c7991363626c798f37763cfedfdb1e7f6c798f3fb6aed91b236c686c8992324676c4d8ab156c8f25e4b64792d91b23c9682c79903206aed95b2b6b66ec8991b2365ac4d8a3146cb84b08b658b2d95b2c4a66ac798fb1f6c8d95b2bca⟩,
⟨90,5,[w 60,w 0,w 1,w 199,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f3776aed91b236c676c4d8ab15682c79903206aed95b2b6b65ac4d8a31466ac798fb1f6c8d95b2bca644d7dafb22626c899135f63cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 60,w 0,w 1,w 3,w 74,w 4,w 2],hints 0x189b576bac4e1a35776ad5e1fb13788c4d8f3576b4c7989b1e63cddd8f44945cc79abb646c8db19db1362ac55b2449c56d91a0b1e640c81abb656cadad96b13628c51b2c49894d959ab1e63ec7db23656caf298cb5f6bec6589b19632d7d9132263cc658f361632cf98db1b632cc58d31a⟩,
⟨90,6,[w 60,w 340,w 0,w 3,w 5,w 4,w 2],hints 0x62ad5daeb156aeec1abbb562aef98abc463cd5dbbb1e62ac798f3777f6c798f3fb6aed95b2b6d65cc558b3168b2d95b2c4a66ac798fb1f6aed91b236c6c8c55e4b15792d91b23c9640c81b2b646caf29923636c6c918ab24648d8d8db2463cc9192363648ce192b25648d8db2324⟩,
⟨90,7,[w 60,w 0,w 1,w 3,w 5,w 4,w 2],hints 0x189bb0626ef9abb5777cec1aeb136aec4f143576af125d83b0892d5dabd36760ed714313627125df3be892c4d89a1377cf118f36a63cdddabb576eeda9ad31e6aec79bbb13626c79df31e63cc4d8f37777cdddfd9f77f6c7a24b1e63d8a18f3fb892fee9b3576aed91b53646c8d5db25366d4db1b233b676f2589b13792ced8ab64626c55e4e2b792d9224b646c98a1b23c9892f25b23416828c18f31ec52d059036463cc831b3576aed95b53656cad5db2e376d4dadb2b2d65b8dd89b13c6ccb58a365626c531b4598b2d9624b656cb165b2e37893129b2b3566b8dd8f31ec6ccd58fb6563cc7f1b3646c8d95e4b656cad91b2e37792f2991357644d8dd83636c6d5db1b22760c89b1b13626c89df322644c4d9136377cd8ef4a2f632c8a24b226c6c798f3227f6c899131e644d8dfdb63644d9191343792d0da1b64648c89e4b24644d9591337c6ccdd9bb65646c8b1bb23⟩,
⟨90,7,[w 60,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x189b576bac4dabbb06aeed589bbe626f118f3576b4c7989b1e63cdddfdb1e63cfedabbb06aeec189bbe626efa3a44963cfed8f3fb6aed91b236c676c4d8ab15792d91b23c9682c7990320792d91b23c96aed95b2b6b65ac4d8a3148b2d95b2c4a66ac798fb1fc6cd95b2e376c8d95b2bca6aeec1abbb0626ef989bbebd31258f3fb63cfed913226c8f25b23c96cb289b2b05⟩,
⟨90,7,[w 60,w 0,w 1,w 3,w 5,w 9,w 4,w 2],hints 0xc4dabb5d760d5ddf3136af125aba2862712589a1bc5112624a0d63cd5dad31e626c798f37763cfedfdb1e7f6c798f3fb6aed91b236c676c4d8ab156c8f25e4b64792d91b23c9682c79903206aed95b2b6b65ac4d8a3146cb8df1b3658b2d95b2c4a66ac798fb1f6c8d95b2bca644d8db1b22626c8991363c22c898cb2263cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 0,w 1,w 7,w 73,w 9,w 4,w 2],hints 0xc4dabb5d76ad5de231363cd5dad31e626c798f37763cfedfdb1e644d8db1b22626c899136364483115b2263cc89913636aed91b236c676c4d8ab156c8f25e4b64682c7990320686c89923246aed95b2b6b65ac4d8a3146caae709b6566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 39,w 9,w 4,w 2],hints 0x3136aed75dab57788c4d0b357ad4c4f50c4963cd5dad31e626c798f37763cfedfdb1e63d1251a31e644d8db1b22626c8991363644835163226451274bb2263cc89913636aed91b236c676c4d8ab156c8f25e4b646c9126dcb64682c7990320686c89923246aed95b2b6b65ac4d8a3146cb7ab4d3656cb1262536566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 7,w 3,w 5,w 9,w 4,w 2],hints 0xc4e4d313612d5dabb09612d76be49a761289abb57aeac25df4a2626c4e753576af12675449892d5dabb099d48a67531362712675449892c4d89a1d9d48727530861112675449892c2224a359d48498f36a63cdddabb576eeda9ad31e6aec79bbb13626c795bb1e63cc4d8f37756eddd8f2b863cfed5bbfb7f6ae1fdb1e56ec79fd9f87f6c7a24b1e63d3a98f3fb892fed91357644d8d84b636c6d5db1b223d6c89b1b13626c88f2322644c4d91363a70d8d912bb6448cd1923145aaed5e322a70c8ae94e6632c8a24b226c6c798f3227f6c899131e644d8dfdb63612d5dabb646d4d91b23576c96e1b536c6c8ced9dbc9626c4de4b3b62ad9189b156c95c9b23c9944f25e4db8792d92513647936e1e4b64892d91b25b86c8f2624bc96c8d05a0db863cc7a76341640d918f320792d0da1b64644c89b2343648f2591324b70d5dabb656d4d95b2b576cb39db536b6cacb596ce7626c4edc32d628d9589b146cb289b2ce7ae4c16dc4a2944d96b9365b711662cb65892d95b2c596cb39e24c4a6cacd59ace763cc7adc33563ed958f31fb70cdd9bb65644c89b2b3764739d91323b70d91b2365792d95b2b646cb6e1e4bca⟩,
⟨90,7,[w 0,w 1,w 7,w 3,w 341,w 4,w 2],hints 0x626ec189bc49d6f11e23b0788c4e4d313d650d21a449760ec224c346afa69d8357af0c4d89c49788f1224b13627619e23c463cfb18f377760dddbbbec6eec79d831e6eec4d89b1e788c798f31363cddde23776eeae1bbb1e892c798f2b863cdde24b776451b591363760d8db1c6d6c6c89d83226c6c4d89b22788c8991313644d8de23636c6c118cb22892c8991304644d8e24b636c6c798f3227f6c899131e644d8dfdb639d6ec1d83647d8d91b23b06c9ab5f63ed6c8ced9dbc9626c4de4b3b62ad9189b156c9ab5b26ad893126b66ad946d9224b646c8d05a0ead63cc7ab5b41640d918f320792d0da1b64644c89b2343648f2591324d5af31e6365760d95b2bcc6cb91dd83b16cacb596e47626c4f56b2d628d9589b146cb165b2e4789312756c59894d9624b656cacd59ae4763cc7b56b3563ed958f31fd5acdd9bb65644c89b2b3764791d91323d5ad91b2365792d95b2b646cbab5e4bca⟩,
⟨90,8,[w 77,w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0xc2584bab612ec1d8313934c4eb4c34869125d83b08930d1dab09760ed6b4b13627126b4c49892c4d89c9aad28798f3ec63cdddd83776eefb1bbb1e760c79bbb13626c7a4d31e63cc4d8f37756edddfd9fa7f6c7a24b1e63d5a58f3fb892fed9146d644d8dd83636c71b5b1b22760c89b1b13626c8a4d322644c4d91363a70d8f35d67632c8a24b226c6c798f3227f6c899131e644d8dfdb63612ec1d83647d8d91b23b06c95f1f63ed6c8ced9dbc9626c4de4b3b62ad9189b157935f1e4b64892d91b257c6c8f2624bc96c8d05a0d7c63cc7ab5b41640d918f320792d0da1b64644c89b2343648f2591324af8f31e6365760d95b2bcc6cb5a1d83b16cacb596d68626c4ebe32d628d9589b14af91662cb65892d95b2c596cb5a224c4a6cacd59ad6863cc7abe33563ed958f31faf8cdd9bb65644c89b2b376475a191323af8d91b2365792d95b2b646cb5f1e4bcab71269abca2760d5f00b0977d28989b13ad32691bb08893125845696115a624c4956edddbbc9a63cc795c3776ef2698f31ea70d8db1c9a644c895db636c726991322944d91b257c792f26be3646c9289e4bc9af8d95b2ca2af928a513656cb5f2b4305⟩,
⟨90,9,[w 0,w 1,w 7,w 3,w 5,w 4,w 2],hints 0x470c4dd8313612ef9abb57612ef9d835d46cc4dabb13610c21abb57611125d83b0611125abb576108a9d83b5610c2189b13611125df3be61112589b1361087ddf3c4572c79b531e612dddabb57612dddb535a412c79abb1e572ddd89b13404c79df31e572c7989b1e3feddddf377610fecfdbfb610c7a24b1e610c798431e572fee24bfb578c89abb22612d8dd8363612d8dabb633d8c89d8322578d8d89b133cac89df322578c8989b223bcd8ddf3636094fd82319944c8a24b22578d8d8f31e95cc89fdb22572c898f3223b8d8dfdb63944c2dabb57944d91b5364944d91abb64945289b536c944d919db3b944f2589b13944f259db15944d9189b15944f26513c9944d9224b64944d9251364944f2624bc9944d91a0b419452898f31e944c29a0b20944d918f320944f25a1b43944d9191322944d91a1b24944f2591324945289abb57944d95b5365944d95abb65944c15b536b944d9596b2d944c1589b1394528996b14944d9589b1494528a2cc59944d9624b65944d962cb65944c1624c4a944d959ab35944c158f31e9452899ab1f944d958f31f9452899bb37944d9591322944d959bb23944c1591323945289b2364944d95e4b65944d95b2365945289e4bca⟩,
⟨90,9,[w 0,w 1,w 6,w 467,w 3,w 5,w 4,w 2],hints 0x56ec4dd73139a2ef1abb579a2ef1d735d56ec4dabb13610c21abb57610d7dd735f610d7dabb5f610addd73b5610d7d89b1361111dde3bc61111d89b13610d7dde35f56eaddb536a9a2fe5abb579a2fe5b536a56eaddabb5756eae589b1356efe5de3bc56efe589b1356eaddde3c0610fe55bbf9610c21afb5f610c218436156eaddb536a9a2c25abb579a2c25b536a56eaddabb5756eae589b1356ebe5de3bc56ebe589b1356eaddde3bc6115115bb19956c0dafb196114558431e956c0dfcb1e958c89abb22958d8dd7363958d8dabb63958c89d7322958d8d89b13958c89de322958c8989b22958d8dde3639592b1afb5f958c8a23b22958c89afb22958c2223c49958d8e0e363958c89fcb22958c8a0e322958d8dfcb63958d8d82363958c8a56322958c8982322958d8e56363956c2dabb57956d91b5364956d91abb649572adb536c956d919db3b956f2589b13956f259db15956d9189b15956f25afb5f956d9223b64956d91afb64956f2623bc9956d9255b649572adfcbf9956c2a55b0a956d91fcb64956d9255b649572ad81b03956c2a55b06956d9181b64956f25a1b43956d9191322956d91a1b24956f25913249572adabb57956d95b5365956d95abb659572b5b536b956d9596b2d9572b589b139572ad96b14956d9589b149572adafb5f956d9623b65956d95afb659572b623c48956d96043659572b5fcbf99572ae043fa956d95fcb65956d9581b659572b655b059572ad81b03956d9655b659572ad9bb37956d9591322956d959bb239572b1913239572adb2364956d95e4b65956d95b23659572ade4bca⟩,
⟨90,7,[w 0,w 1,w 6,w 71,w 86,w 5,w 4,w 2],hints 0x764d69aeb5d632d7dafb196bec658cb5f63cd69d931e626c798cb1e63cd7db535a6eefe5fcb776e8c65b0b196eec79fcb1e644d8db1b226c6c8991363632c89911ed63cc8991363644de9b33226b4d91b24366c8f25e4b6467cc658db1b682c79903206c8dddbcb64686c89923246b4d95b2bb36cb0fe20365662c658d31a66ac798fb1f6cadddbc36566ec8991b236c8d95b2bca⟩,
⟨90,7,[w 334,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x189baa75cc4d8cb5f6bec6589b19632d7d8f3776eec7989b1e63cddd8cb1e63cd85913636c6c8989b22644d8d8cb226447b98f322644d8dd73646c8fad9db1362ac559f319636c6da0b1e640c81a1b22648c91e5b656caebd96b13628c5198b19634c699ab1e63ec7d9bb22646c8db23656caf29abb5787ec4dde3136bec65afb196eec79bbb1e6c6c89b1b226c8f25b23c96cac0db2b05⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 86,w 5,w 9,w 2],hints 0x1d735d632d7dafb196330f61fb19626d7584b13626ef2ef313632c4d8cb5f6ded75ad35d6eefe5fcb77632c5d8cb6163cc7989b77644d8db1b226450fe21b22632c89911ef626c89913636c6c89913636bad91b236c6c8f25e4b6467cc658db1b676c4d8ab156c8dddbcb64686c89923246bad95b2b6b6cb0fe20365662c658d31a65ac4d8a3146cadddbc36566ec8991b236c8d95b2bca⟩,
⟨90,7,[w 77,w 0,w 1,w 6,w 3,w 86,w 5,w 2],hints 0x632d7dafb19626ea9d7313632c4d8cb5f7d4dddbbbb2632c5d8cb6163cc7989b77644d8db1b22632c89911f0626c89913636c6c899136375cd91b23eb67cc658db1b676c4d8ab156c8dddbcb64686c8992324796d95b2baf662c658d31a65ac4d8a3146cadddbc36566ec8991b236c8d95b2bca6bad75afb196bec65de3136eefe5bbbf96c6c89b1b226c8f25b23c96cb101b2c3f⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 86,w 5,w 4,w 2],hints 0x11f3ae75d0fdabb5787eeb9aea3d6aed758cb57632d7dd735f6bed5dafb1975cc65afc3f6bec66683196330fd8cb5f9a0d7d1e3ae75cc25abb57612eb9d72ce6aed5ef02b8626c0e1fb13c5ec658cd586bed7e7f319633765afb5f570da9b53776aed5dbbb6a6b48edabb5a6eeae1bbbf987efe5fcab87f2dde1fb777f2c658cb776bec5dbbb19632fe5afb616ef9458f3f9a3ec79fce097f2dde5fb77644d5d9136375cd8db1b576c6c89d73226c71bdb1b2287ec899146f644d8e1fb63cacc658cb22cacc89913196453432b1f16c6c11b1b22cacc8991304644d8f2b3636c6dddb1b227f2c8991377644d8dfcb639a6d5dabb646d4d91b23576c9955b536c6c9185b23c987ef25e4c61792d921fb64792cf99f364632c65b233e636f258cb1b6c9955b23c9606f25e4e55792d9181b646c8e7db26556eedde6939f6f2d91bbb64792d0da1b64644c89b2343648f2591324caad5dabb656d4d95b2b576cb95db536b6cb149b2e5787f0ff2ac52880d961fb65caacc598b65632c65b2b3163595d8cb1a6cac0db2e57caac172ab03606d972ab656cae2db2e576eeddf2ab8b6f0d95bbb65caacdd9bb65644c89b2b3764795991323caad91b2365792d95b2b646cb955e4bca⟩
]
def nb18 : Array Node := #[
⟨90,7,[w 326,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x1d5357778d5d8cb5f6bec65afb19632d7d8f3576b4c79bbb1e63cddd8cb1e63cd85913636c6c89b1b22644d8d8cb226447c98f322644d8dabb646c8db1b23c9792d919f319636c6da0b1e640c81a1b22648c91abb656cadadb2bbc77ad9598b19634c699ab1e63ec7d9bb22646c8db23656caf2a1a35775cd5d89b13632d7d8cb5f63cddd8f377644d8d91363606d930b36460ad9581b65⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 359,w 5,w 4,w 2],hints 0x189c34626ef1abb577790d1aeb136aec4d8cb57632dd270b546e8d5dabb199c2c65ba313626c65de319632c4d8cb74778dd2fa2b86d4c0dabb57480ef1de2f9626c4d7cbbc778b3989b13c64dd1ba561632c6681b746bf78d8cb1963cadd8f3f96aed5dfcd5b6b4c79abb1e570c4d89b1e778c798f31363caddde3c07f2c658cb1e9c2c798f31963cfe55bbf963d9758f3f9a5edddfce0d7f2c7a6b31e644d5d91363868d8db1b576c6c8a1a3226c6c4d89b22778c8991313644d8dde363cc8c658cb22cc8c8991319645387321f3644c119137acc8de9bd3046f4c8b323226c6c798f3227f2c899131e644d8dfcb63ab6d5dabb64868d91b23576c998e1a4366c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c998db23c9606f25e4e63792d9181b646c8d05a0e6363cc7a71b41640d918f320792d0da1b64644c89b2343648f2591324cc6d5dabb65868d95b2b576cb9961a4356cacb596e65626c4f31b2d628d9589b14cc6cc598b65632c65b2b316359958cb1a6cac0db2e65cc6c1731b03606d9731b656cacd59ae6563cc7b31b3563ed958f31fcc6cdd9bb65644c89b2b3764799191323cc6d91b2365792d95b2b646cb98de4bca⟩,
⟨90,8,[w 41,w 0,w 1,w 6,w 137,w 5,w 4,w 2],hints 0x15bbae75cf01abb57780eb9aeab76aed758cb57632dd1d73746e8d5dabb1975cc65ba43f6e8c65e03196330fd8cb74780dd15bbea7d4fe5abb577f2fa9d92b76aed5f36ab7626fe5e03137f2c658cb086e8c5d84319632fe5ba374644d5d9136375cd8db1b576c6c89d73226c6f71b1b22780c89913dc644d8de0363b08c658cb22b08c8991319645342c21f46c7071b1b227f2c899141c644d8dfcb639a6d5dabb646d4d91b23576c960db536c6c8f01b23c987ef25e4bc0792d921fb64792cf99f364632c65b233e636f258cb1b6c960db25837f2fe66ad8361cd91fcb64792d0da1b64644c89b2343648f2591324b06d5dabb656d4d95b2b576cb615b536b6caf45b2d85780f02c1bd1782d95e0365b06cc598b65632c65b2b316356158cb1a6cb021b2d857f2fe6c1c087f4d95fcb65b06cdd9bb65644c89b2b3764761191323b06d91b2365792d95b2b646cb60de4bca56ed5dad3776d4d69bbb576aeaddb536a6ef0fdbbaf9780f017cc3f87eddde0377b00addb0b77632c655bd2b63cdddfcb1eb08d8db1b77644c89bbb636c7611913226eed91b239f792de5cfb646c8ddde4b776eed95b2b8bb06de1c5b656caddec2b77⟩,
⟨90,7,[w 41,w 159,w 0,w 1,w 6,w 5,w 4,w 2],hints 0x764d5dd9357632dd1abb196e8c658cb74644d8db1b226c6c8991363632c89911f56aed91b236c6c8f25e4b6467cc658db1b686c89923246aed95b2b6b6cafc1f8b65662c658d31a66ec8991b236c8d95b2bca764d5dd9357626c4d8cb74632dd191363644d8de4b64792d91fd365810d958f35a6aec79bbb1e63cdddb0b1e6c6c898f322640c81a0b1e63ec7d9ab1e6eec798f377⟩,
⟨90,8,[w 41,w 0,w 1,w 6,w 71,w 5,w 4,w 2],hints 0x189bb2626ef1abb57778ec9aeb136aec4d8cb57632dd1d93746e8d5dabb19764c65ba313626c65de319632c4d8cb74778dd3372b76d4fe5abb57486fc1f83f9626c4dfcbf0780add89b137f2dd1ba308632c65843746e8fe58cb19644d5d91363764d8db1b576c6c89d93226c6c4d89b22778c8991313644d8dde363b44c658cb22b44c8991319645386d11f66450719137a7f2de9bd41c6f4c89fcb22ab6d5dabb64868d91b23576c96861a4366c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c9685b25a17f2fe6725a1616d91fcb64792d0da1b64644c89b2343648f2591324b42d5dabb65764d95b2b576cb68dd93b36cacb596da3626c4ed0b2d628d9589b14b42cc598b65632c65b2b3163568d8cb1a6cb021b2da37f2fe6d0c087f4d95fcb65b42cdd9bb65644c89b2b3764768991323b42d91b2365792d95b2b646cb685e4bca63cd5d8f309764d6984b576aec79d931e4770fe1fb1e626c798f43f63cae189b13b2caddafb1e632c7a80d326eec79fcb1eb44d8db1b1e644c898f36363d6899132263cd9190341792c81a0b64682c79e4b1e63cd958fb35b42c7d9ab6566ac7ad1b1e⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 5,w 4,w 471,w 2],hints 0x6aeda9abb6a626d5daeb13626ef21fb13632dd1abb19632d7e23b19626c658cb746d4d5db5357610fe58f31e626fe589c3f632c5d8cbf9644d8db1b22644d8db1b22626c8991363632c89914496c6c89913636aed91b236cbf4d91b2303676c4d8ab1567cc658db1b6c8fe71db64686c89923246aed95b2b6b606d95b2b0565ac4d8a314662c658d31a6cafe5fd36566ec8991b236c8d95b2bca⟩,
⟨90,7,[w 38,w 41,w 0,w 1,w 3,w 5,w 4,w 2],hints 0xc4dabb5d626c65ba357632c4d8cb196e8da9abb6a6aec4dde313780c5d8cbfb6aed91b236c676c4d8ab1567cc658db1b6c8fef14b646aed95b2b6b65ac4d8a314662c658d31a6cafedfe3656c8d95b2bca6aeda9abb6a87ec4e1fb136bec658f31e6c8f25b23c96cb399b2ce7644d8db1b22626c8991363632c89911f76c6c8991363644d0d92324644cdd91b23644d8db1b22⟩,
⟨90,7,[w 68,w 41,w 0,w 1,w 6,w 3,w 4,w 2],hints 0x189b576bac4db53576d4d5d89bbc626f01913636c6c8989b22644d8db1b22644d8dabb646c8db19db1362ac55b23f99d8d91a1b22648c91abb656cadad96b13628c51b2bf97f4d959bb22646c8db23656caf29abb6a6aedaa1eb1388ec4d8f31e6c6c89b1b226c8f25b23c96cb161b2c48632dd1abb19626c658cb7462ec658cbf9644c65911f7632cf98db1b632cc58d31a632d7f28319⟩,
⟨90,8,[w 41,w 0,w 1,w 6,w 3,w 5,w 9,w 4,w 2],hints 0x189b576baeb9abbbc626c65ba357632c4d8cb196e8c6523b08632da9abb6a6aec4dfcb1356eae1fcbf956ec5d8cbf9644d8db1b22626c899136364491aa2b22632c89911f86c6c89913636aed91b236c676c4d8ab156c8f25e4b6467cc658db1b6c8fe676364686c89923246aed95b2b6b65ac4d8a3146cb51aa2365662c658d31a6cafe5fd36566ec8991b236c8d95b2bca6aeda9abb6a47ac4d7cb1359cae122ab86bec658f31e6c6c89b1b226c8f25b23c96cb395b2ce7⟩,
⟨90,7,[w 336,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f6d2d5dbbb57626fe589b77632c5d8cb61644d8db1b22626c8991363632c89911f96c6c89913636aed91b23eb676c4d8ab1567cc658db1b6c8dddbcb64686c89923246aed95b2baf65ac4d8a314662c658d31a6cadddbc36566ec8991b236c8d95b2bca6aeda9abbae87ec4dde3136bec65afb196eefe58f31e6c6c89b1b226c8f25b23c96cac0db2b05⟩,
⟨90,8,[w 77,w 41,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x1d53ae626c65ba374632c4d8cb196e8fa9d73b2764c4dfcb1356ec5d8cbf9644d8db1b22626c8991363632c89911fa6c6c899136375cd91b23eb676c4d8ab1567cc658db1b6c8fe6b5b64686c8992324796d95b2baf65ac4d8a314662c658d31a6cafe5fd36566ec8991b236c8d95b2bca868eba1a3ae47cc4d7cb136bec658f31e6c6c89b1b226c8f25b23c96cb599b2d686aed5dde3136e8c65ba31956efe55c3f96c6c89b1b226c8f25b23c96cb511b2d46570be524af9⟩,
⟨90,9,[w 41,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x494c4dd7313ab6ef1abb57ab6ef1d735d490c4dabb13610c65abb19610dd1d7374610dd1abb57610c65d7319610dd189b13610c65de319610c6589b19610dd1de37456eae1b536aab6fe5abb57ab6fe5b536a56e911abb57570ae189b1356efe5de3bc570fe589b1356e909de3c0610c2184317610c218cb19610fe55bbf9a8ac89abb22a8ad8dd7363a8ad8dabb63a8ac89d7322a8ad8d89b13a8ac89de322a8ac8989b22a8ad8dde363a8b5158cb19a8ac8aa2b22a8ac898cb22a8ac22a29fba8ad8e0e363a8ac89fcb22a8ac8a0e322a8ad8dfcb63a88c2dabb57a88d91b5364a88d91abb64a89511b536ca88d919db3ba88f2589b13a88f259db15a88d9189b15a88f259f33ea88d918cb19a88d919f31ba88f258cb1ba88d92a2364a89511fcbf9a88c2aa230aa88d91fcb64a88f25a1b43a88d9191322a88d91a1b24a88f2591324a89511abb57a88d95b5365a88d95abb65a89519b536ba88d9596b2da8951989b13a8951196b14a88d9589b14a8951198b31a88d958cb19a88d9598b1aa895198cb1aa88d9604365a89519fcbf9a89512043faa88d95fcb65a895119bb37a88d9591322a88d959bb23a8951591323a89511b2364a88d95e4b65a88d95b2365a89511e4bca570905abb57ab6c25b536aab6c25abb57570ae1b536a5708fe1fc3f570be589b13570be61fc3f570ae189b136112ad5bb5fa88c0d8cb196113dd8431ea88c0dfcb1ea8b515b1b63a8ac1191322a8ac11b1b63a8b51591322a88c0db2364a89511e4bc9a89511b2364a88c0de4bc9a89511b2b65a88c0ea2303a88c0db2b65a89512a3305⟩,
⟨90,7,[w 205,w 0,w 1,w 6,w 3,w 23,w 4,w 2],hints 0x1d7357778d5d8cb577dcc65883196d4d5dad35a6eeef1e0377632c5d8cb77644d8db1b226c6c8991363632c89913636c6c89913636aed91b236c6c8f25e4b6467cc658db1b6c8dddbcb64686c89923246aed95b2b6b6caef1deb65662c658d31a6cadddbc36566ec8991b236c8d95b2bca6aed7dafbae6beef1e235f6bec6581b196bedd18f31e6c6c89b1b226c8d7db23766cad7db2b75⟩,
⟨90,8,[w 205,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x15bbae75cef1abb57778eb9aeab76aed758cb57633941d73ae9a0d5dabb1975cc666843f620c65de3196330fd8ca4c778ef15bb6a6d4dddabb576eeda9ad2b76aed69bbbf06eefe5de3bc7f2fc1e0377778dddfcb19632dde683176eec658cbf956efe591357644d8dd73636c6d5db1b2275cc89b1bda6c6c89de322644f6991363778d8f18319632c8b18322644c65914d0c607f5b1b776c6c89fcb22644ddd913637f2d8e69b576aed91b53646c8d5db262f6d4db1b23bc6c8f25f83c9792ef1e4b647e0d91e4b3e67cd918cb196c8cf98dbc9632c6db239f6c98bdbbb779a4e7dbcb646eed91e4b43686d91913226c8d0d923c9644c9317b576aed95b53656cad5db2e316d4dadb2bcf6cb8c5de3bcc5ef3ddeb65778d9717b31662d958cb196cacc58d631632c69b2b8b6cb8c5bbb77c5ee2dbc3656eed9717b3766ed95913226cacdd91e30644c8f17b646c8d95e4b656cad91b2e2f792f295bb576aec25d73ae612d5dabab775cebb2ac3f87f4a1de3bc9fd0fd89de0778c4eecab76bec0d8cb19c58dddbbd447f2fe67bb7763d9cdfcb1ec60d8db1b04644c89823636c78c191322606d91b262f792f2717b646c8c0de4bc9c5ed95b2b03c5ec0d81b656cb8bf18b05⟩,
⟨90,8,[w 0,w 1,w 6,w 137,w 3,w 23,w 5,w 4,w 2],hints 0x1d7357778d5dabb5f6beeb9afbbc7890d1abc346af0fdde319632da9abb5a6b4dddde3c06e8d7db0b616eeadd5c3777d4d5df53577e0ef12635f610d7ef05dfbb97658f31e644d8db1b226c6c89913636bec89911fe6c6c89913636c6c89913636c6c89913636aed91b236c6c8f25e4b646bed91b23766c92fe613646c8dddbcb646c933187364686c89923246aed95b2b6b6caef1deb656bed95b2b756cb3065fb656cadddbc3656cb33a6636566ec8991b236c8d95b2bca⟩,
⟨90,9,[w 0,w 1,w 6,w 137,w 3,w 5,w 4,w 2],hints 0x5f2addd73ae9c4ef1abb579c4ef1d735d56eaddabb5d9a0c65abb199c4d7dd735f9a0d7dabb5f56ec65d73199a0d7e1fb5f5f2c65de3199a0c661fb1949cd7dde35f56eaddb536a9c4dddabb579c4dddb535a56eaddabb5a56eddd5bb775f2be5de3bc5f2be55bbc056e9098cb199a0dddafb5f9a0ddd8cb1956eaddafb6156eaddf53ea9c4c25abb579c4c25f53ea56eaddabb5756f5415bb1397ec0dde31356e9358cb199a0c21afb5f9a0c218cb1956eaddafb5f5f347d7cb1e97ec0dbbb1e980c89abb22980d8dd7363980d8dabb63980c89d7322980d8ded363980c89de322980c89ed322980d8dde3639813018cb19980c8a23b22980c898cb229807fe23c49980d8dbbb63980c8a60322980c89bbb22980d8e60363980d8d82363980c8a60322980c8982322980d8e6036397eaddabb5797ed91b536497ed91abb6497f2fdb536c97ed91de36497ef261fbc997ef25de3c997ed921fb6497ef259f33e97ed918cb1997ed919f31b97ef258cb1b97ed91cfb6497f2fdbbb7797eaddcfb7997ed91bbb6497ed925fb6497f2fd81b0397eade5fb0e97ed9181b6497ef25a1b4397ed919132297ed91a1b2497ef259132497f2fdabb5797ed95b536597ed95abb6597f305b536b97ed95e7b6597f305de3bc97f2fde7bbd97ed95de36597f2fd98b3197ed958cb1997ed9598b1a97f3058cb1a97ed95c5b6597f305bbb7797f2fdc5b7897ed95bbb6597ed9581b6597f3065fb0597f2fd81b0397ed965fb6597f2fd9bb3797ed959132297ed959bb2397f3019132397f2fdb236497ed95e4b6597ed95b236597f2fde4bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 5,w 4,w 514,w 2],hints 0x32f2f96d4c0dabb57626be589bf06aed5df85056bac4dabb136277c589bf0a68ef1f86187e0c4e72b13632d5d8cb5fa0ad7dafb576bec655cb19632c218cb74572dd1ba3086e8c655cb196bec4d89b197e0c658cb13632d7df835f63cadd8f3f96aed5dfcd056b4c79abb1e63d7d58f3f9a5edddfce047f2c7a6b31e5f2c4d89b1e5f2c798f31363cbe55bbc07f2c658cb1e6bec798f31963cfe5afb5f644d5d91363bdcd8db1b576c6c8af7322644c119137abdcde9bd3046f4c8af73226c6c4d89b227e0c8991313644d8df8363bdcc658cb2288ec8991319644ae623c496c6c798f3227f2c899131e644d8dfcb63a0ad5dabb64a0ad91b23576c97b6e25ed6c97b5b23c9606f25e4ded792d9181b646c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c8d05a0ded63cc795bb41640d918f320792d0da1b64644c89b2343648f2591324bdad5dabb65bdad95b2b576cb7bef6def6cac0db2defbdac16f6b03606d96f6b656cacb596def626c4ef6b2d628d9589b14bdacc598b65632c65b2b316357bd8cb1a6cacd59adef63cc7af6b3563ed958f31fbdacdd9bb65644c89b2b376477b991323bdad91b2365792d95b2b646cb7b5e4bca⟩,
⟨90,9,[w 0,w 1,w 6,w 3,w 5,w 4,w 468,w 2],hints 0x5f2be5b536aa0ac25abb57a0ac25b536a5f2941abb575f2c4dd7313a0afc1abb57a0afc1d73ae5f2c4dabb135f2be68fbbc9f6c4d81b13a00c65abb19a0ad7dd735fa00d7dabb5f572c65d7319a00d7d8435f5f2c657cb19a00c65843195f2d7d5cb5fa00d7d89b135f2c65f8319a00c6589b195f2d7df835f56ec79b531ea0afe5abb57a0afe5b536a56ec79abb1e5f2be6a83779f6c7981b1e5f2be589b135f2c797cb1e5f2be55bbc0570fe58cb19a00c79afb1ea00c798cb1e56efe5afb5f9f8c89abb229f8d8dd73639f8d8dabb639f8c89d73229f8d8d823639f8c8a7e3229f8c89823229f8d8e7e3639f8d8d89b139f8c89f83229f8c8989b229f8d8df83639f93f18cb199f8c8a23b229f8c898cb229f8ae623c499f8d8d8f31e9f8c89fcb229f8c898f3229f8d8dfcb639f6ae5abb579f6d91b53649f6d91abb649f73edb536c9f6d927db649f6f2581bc99f6f267dbc99f6d9181b649f6d919db3b9f6f2589b139f6f259db159f6d9189b159f6f259f33e9f6d918cb199f6d919f31b9f6f258cb1b9f6d91a0b419f73ed8f31e9f6ae1a0b209f6d918f3209f6f25a1b439f6d91913229f6d91a1b249f6f25913249f73edabb579f6d95b53659f6d95abb659f73f5b536b9f6d9581b659f73f67db059f73ed81b039f6d967db659f6d9596b2d9f73f589b139f73ed96b149f6d9589b149f73ed98b319f6d958cb199f6d9598b1a9f73f58cb1a9f6d959ab359f73f58f31e9f73ed9ab1f9f6d958f31f9f73ed9bb379f6d95913229f6d959bb239f73f1913239f73edb23649f6d95e4b659f6d95b23659f73ede4bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 337,w 5,w 4,w 2],hints 0x17cbae75cef1abb57778eb9aeab76aed7695b576aedd1d73746e8d5dabab775ceb9ba43f6e8be5de3bca570fdfb374778dd15bb576aec25b536a612d5dabab76d4daaac43f6279d5de313c390fe1fccc778ef339af9632c0dba31963cda98f3f96aed5dfcb6a6d4c79abb1e5f2fc188b1e778c798f3f063cbe5de3c07f2dd1ba31ea56c798f37463cfe55bbf97f3511fcb1ec48c798f4f763cfe6ecb77644d5d9136375cd8db1b576c6c89d73226c6f69b1b22778c89913da644d8dde363c7edd1ba322c7ec89913746454af1fa016f4c11bd322c7ec8991304644deb1fb7a6c6c798f3227f2c899131e644d8dfcb63a5ad5dabb646d4d91b23576c98f9b536c6c8ef1b23c97e0f25e4bbc792d91f8364792e6dcdb646e8d91b239b6c8f25ba3767938f9e4b64606d91b263e6c8f2581bc96c8d05a0e3e63cc7a96341640d918f320792d0da1b64644c89b2343648f2591324c7cd5dabb656d4d95b2b576cb901b536b6caf3db2e40778ef31f3cf77ad95de365c7ce1dc3b656e8d95b2b876cb901ba375c7cc0d81b65c7cd95b2b036cb9031f3056cacd59ae4063cc7b1f33563ed958f31fc7ccdd9bb65644c89b2b376478fd91323c7cd91b2365792d95b2b646cb8f9e4bca⟩,
⟨90,9,[w 338,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x5f2be5d73aea66ef1abb57a66ef1d735d5f2addabb5da56c65abb19a66d7dd735fa56d7dabb5f56ec65d7319a56d7e1fb5f5f2c65de319a56c661fb195f2d7dde35f56ec79b531ea66fe5abb57a66fe5b536a56ec79abb1e5f2be55bb115f2c797cb1e5f2be5de3bc56efe58cb19a56c79afb1ea56c798cb1e56efe5afb5fa40c89abb22a40d8dd7363a40d8dabb63a40c89d7322a40d8ded363a40c89de322a40c89ed322a40d8dde363a414818cb19a40c8a23b22a40c898cb22a4080a23c49a40d8d8f31ea40c89fcb22a40c898f322a40d8dfcb63a3eaddabb57a3ed91b5364a3ed91abb64a3f47db536ca3ed91de364a3ef261fbc9a3ef25de3c9a3ed921fb64a3ef259f33ea3ed918cb19a3ed919f31ba3ef258cb1ba3ed91a0b41a3f47d8f31ea3eadda0b20a3ed918f320a3ef25a1b43a3ed9191322a3ed91a1b24a3ef2591324a3f47dabb57a3ed95b5365a3ed95abb65a3f485b536ba3ed95e7b65a3f485de3bca3f47de7bbda3ed95de365a3f47d98b31a3ed958cb19a3ed9598b1aa3f4858cb1aa3ed959ab35a3f4858f31ea3f47d9ab1fa3ed958f31fa3f47d9bb37a3ed9591322a3ed959bb23a3f48191323a3f47db2364a3ed95e4b65a3ed95b2365a3f47de4bca5f2addb536aa66c25abb57a66c25b536a5f2be5abb575f33ed7cb13a3ec0dde3135f2949ba374a56c218cb19a56c21ba3745f2be58cb195f32fd7cb77a3ec0d8f31ea41481bd37aa40c1191322a40c11bd37aa4148191322a3ec0e8fb03a3f47db2364a3f47d7cb0ea3ec0db2364a3f47e90b05a3ec0db2b65a3ec0e8fb03a3f47db2b65⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 342,w 5,w 9,w 4],hints 0x1d5313626c658cb5f632eb9dab196aec4daeb136aeeb981b576bec65afb19626c798f37763ceb9d931e632c798f36163cd5dad31e626c8991363644eb9d8322632c8991449644d8db1b2263cc8991363676c4d8ab156c8f25e4b6467cc658db1b6aed91b236c682c7990320686c899232465ac4d8a3146caeb9d7b65662c658d31a6aed95b2b6b66ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 342,w 5,w 4,w 2],hints 0x189bae626fc2b2baa7e0eb9d73134a8c4d8cc34632d7dd735f6bf0d1afb1975cc65afb13626c65f8319632c4d8cb5f7e0d7efaab86aec0dd7357c92fc1f8566626c4e833f077979589b13572d7dafb08632c658435f6beae58cb1963cadd8f37775cdddbbd656eec79d731e6eec4d89b1e56ec798f31363cddd5bb77570c658cb1e6bec798f31963caddafb6163d9798f377a5edddbbe0e6eec7a6b31e644f5d9136375cd8db1bd76c6c89d73226c6c4d89b227e0c8991313644d8df8363ccec658cb2288ec8991319644ae623c49644c1191363cced8db1b046c6c8b33b226c6c798f322ccec899131e644d8f33b63acaeb9d7364868d91b23ae6c999a1a4366c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b793999e4b64606d91b26666c8f2581bc96c8d05a0e6663cc795bb41640d918f320792d0da1b64644c89b2343648f2591324cccf2de5b6575cd95b2bcb6cb9a1d73af6cacb596e68626c4f3332d628d9589b14ccccc598b65632c65b2b316359a18cb1acccc0d81b65cccd95b2b036cb9a3333056cacd59ae6863cc7b3333563ed958f31fccccdd9bb65644c89b2b3764799d91323cccd91b2365792d95b2b646cb999e4bca⟩,
⟨90,8,[w 185,w 0,w 1,w 6,w 71,w 5,w 4,w 2],hints 0x189bae626fc1ad35a7e0eb993b136b4c4d8cb5a632d7dd735f6bed69afb1975cc65afb13626c65f8319632c4d8cb5f7e0d7f37ab76d4dddad35a6eefc1bbaf9626c4d7cbf07e0ddd89b13572dd1ba377632c65bbb746c2add8cb19644d699136375cd8db1b5a6c6c89d73226c6c4d89b227e0c8991313644d8df8363b4ac658cb2288ec8991319644ae623c49644ddd9137acd8de9bd3776ccc8ad2b22acad69ad364868d91b235a6c96921a4366c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c8e7db25a46eeddd5bb9f6f2d91bbb64792d0da1b64644c89b2343648f2591324b48d69ad36575cd95b2b5a6cb699d73af6cacb596da6626c4ed232d628d9589b14b48cc598b65632c65b2b316356998cb1a6cae2db2da66eedded238b6f0d95bbb65b48cdd9bb65644c89b2b3764769591323b48d91b2365792d95b2b646cb691e4bca63ceb98f3096b4d6984bae75cc79ad31eb30addde31e626c795cc4788ec798cb1e63d11d8f2b8632c6682ab87f2c79bbb1eb4aae26d31e644c898f5a563d6959132263cf25903416c8c81a0bc9682c79b231e63d6998fb356cac7d9ada466ac79b2b1e⟩,
⟨90,7,[w 38,w 185,w 0,w 1,w 3,w 5,w 4,w 2],hints 0xc4dabbae626c65afb5f632c4d8cb196beda9abb5a6b4c4589b77632d7d8cb616aed91b236c676c4d8ab1567cc658db1b6c8dddbcb646aed95b2b6b65ac4d8a314662c658d31a6cadddbc3656c8d95b2bca75cd5dd7357778c4e24b19892c658f31e792d91e4b649ced9673365644d8db1b22626c8991363632c89914496c6c8991363644d0d92324644cdd91b2364594ef3322⟩,
⟨90,8,[w 185,w 0,w 1,w 6,w 3,w 5,w 9,w 4,w 2],hints 0x189b57acaeb9abbf0626c65afb5f632c4d8cb196bec6623c47632da9abb5a6b4c4589b776eeadd5c377632d7d8cb61644d8db1b22626c899136364495ea8b22632c89914496c6c89913636aed91b236c676c4d8ab156c8f25e4b6467cc658db1b6c8dddbcb64686c89923246aed95b2b6b65ac4d8a3146cb54aa8365662c658d31a6cadddbc36566ec8991b236c8d95b2bca4a8d5d84b57b74c4ef2e7eca57d623b1988ec658f31e9d2c8a73322792d91e4b649ced9672b65⟩,
⟨90,9,[w 185,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x5f2c4dd7313acafc1abb57acafc1d73ae4b0c4dabb13ab4c65abb19acad7dd735fab4d7dabb5f572c65d7319ab4d7d89b135f2c65f8319ab4c6589b19572d7df835f56eae1b536aacadddabb57acadddb535a56e959abb5a5f2be55bb115f2be589b1356eddd5bb77570ae18cb19ab4dddafb5fab4ddd8cb1956eae5afb61aa2c89abb22aa2d8dd7363aa2d8dabb63aa2c89d7322aa2d8d89b13aa2c89f8322aa2c8989b22aa2d8df8363aa35458cb19aa2c8a23b22aa2c898cb22aa2ae623c49aa2d8dbbb63aa2c8aa8b22aa2c89bbb22aa2d8ea8b63aa0ae5abb57aa0d91b5364aa0d91abb64aa1541b536caa0d919db3baa0f2589b13aa0f259db15aa0d9189b15aa0f259f33eaa0d918cb19aa0d919f31baa0f258cb1baa0d91cfb64aa1541bbb77aa0ae1cfb79aa0d91bbb64aa0f25a1b43aa0d9191322aa0d91a1b24aa0f2591324aa1541abb57aa0d95b5365aa0d95abb65aa1549b536baa0d9596b2daa154989b13aa154196b14aa0d9589b14aa154198b31aa0d958cb19aa0d9598b1aaa15498cb1aaa0d95c5b65aa1549bbb77aa1541c5b78aa0d95bbb65aa15419bb37aa0d9591322aa0d959bb23aa154591323aa1541b2364aa0d95e4b65aa0d95b2365aa1541e4bca570955d73aeacac25abb57acac25d73ae570ae1abb5756f2fd5bbbcaa0c0d89b13570ae623c47ab4c218cb19ab4c2223c47570ae18cb195f33ed7cb1eaa0c0dbbb1eaa35455c307aa2c1191322aa2c12a8b04aa354591322aa0c0de4bc9aa1541b2364aa1541e4bc9aa0c0db2364aa1542a9305aa0c0db2b65aa0c0ea8303aa1541b2b65⟩,
⟨90,7,[w 372,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x75cd5dde3576aed7dafbae6beef1e235f63cd5dad31e6eec798f3776e8c798f361644d8db1b226c6c89913636bec899120463cc89913636aed91b236c6c8f25e4b646bed91b2376682c7990320686c89923246aed95b2b6b6caef1deb656bed95b2b7566ac798fb1f66ec8991b236c8d95b2bca868d5e1a357626c4d8cb1963cddd8f377644d8d91363606d918336460ad9581b65⟩,
⟨90,7,[w 146,w 200,w 0,w 1,w 6,w 3,w 4,w 2],hints 0x1d7357778d5d8f3576b4c79f831e63cf01913636c6c89b1b22644d8d8f322644d8dabb646c8fadb23c9792d91a0b1e640c81a1b22648c91abb656caebdb2bbc77ad959ab1e63ec7d9bb22646c8db23656caf298cbae6aec6588319632ef18f31963cddd91319644de98cb3e636c6d8cb31634c69abb746aeeb989b136e0c79ba31e6c6c89b1b226c8e6db23766cae1db2b756bec6728319⟩,
⟨90,8,[w 200,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x189bae626ef1abb57778eb9aeb136aec4e70b576aedd1d73746e8d5dabd5b75ceb9ba31362696dde3bc9c2c4d89b74778dd18f3ea63cfe5abb577f2fa9ad31e6aec795cb13626c79de31e63cc4d8f2b7778f01fcb746e8c7a70b1e63cdd18f3f956efe591357644d8dd73636c6d5db1b2275cc89b1b13626c89de322644c4d91363778d8f19b746e8c8b19b22644dd1914e1c66815b1b1e63cc89fcb22644c79913637f2d8eadb576aed91f53646c8d5db26327d4fadb233b676f2589b13792ced8ab64626c55e4b9b736d91ba3646c8e6db23c96e8dd9b23416838c98f31e9c6d059036463cc81e4b43686d91913226c8d0d923c9644c93193576aed95d73656cad5db2e3475cebdb2b2d65b8d189b13c64cb58a365626c531938770ed95ba3656cae1db2e346e8dd5b2b3566b8d18f31ec64cd58fb6563cc7f1933766ed95913226cacdd91e33644c8f193646c8d95e4b656cad91b2e32792f2b31b576af4c1d73aea06d5dabdf475cda967313626be5de3bc5f2c4d89a5a778ef2f1b02632c0dba319c5ac798f5447f2fe67bb1e63d9e1fcb77c66c89913046f4de9823226458cdbd37a606d91b2632792f27193646c8c0de4bc9c64d95b2b03c64c0d81b656cb8cb1a305⟩,
⟨90,7,[w 0,w 1,w 6,w 570,w 3,w 5,w 4,w 2],hints 0x1d7357778d5d8cbae6aec6588319632ef18f3576b4c79bbb1e63cddd8cb1e63cfe5abbae6aeeba433bc626c4dafb196eec79bbb1e644d8db1b226c6c8991363632c899144963cc8991363644d8db1b226aed91b236c6c8f25e4b6467cc658db1b682c7990320792d91b23c9686c89923246aed95b2b6b6caef1deb65662c658d31a66ac798fb1f606d95b2b0566ec8991b236c8d95b2bca⟩,
⟨90,8,[w 159,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x2b2bae75cfc1abb577e0eb9d75656aed5d8cb57632d7dd735f6bed5dafb1975cc65afc866bec65f83196332198cb5f7e0d7d8f36a63cdddabb576eeda9ad31e6aec79bbbf06eec795bb1e63cfc18f37756eddd21b19632c79afb1e63cc658f2b76bed8591357644d8dd73636c6d5db1b2275cc89b1c186c6c89f8322645061913637e0d8f25319632c8a23b22644c659120688f125b1b1e63cc8b25322644c7991363c94d8eb2b576aed91b53646c8d5db26496d4db1b240f6c8f25f83c979303de4b647e0d91e4b3e67cd918cb196c8cf98dbc9632c6db23416839258f31e56ed059036463cc81e4b43686d91913226c8d0d923c9644c9324b576aed95b53656cad5db2e4b6d4dadb2c046cb92df83f0c93011f8b657e0d9724b31662d958cb196cacc58d64b632c69b2b3566b92d8f31ec92cd58fb6563cc7f24b3766ed95913226cacdd91e4a644c8f24b646c8d95e4b656cad91b2e49792f2b333ae75d4d1abb57a0ceb9d75f56aed5ef2b02626c0df83134bac658cb086bed7d84319632969afb5fc5cc798f5506eedde7db1e63d9e5bbb77c94c89913046c6d8d82322645929b1b63606f25e4e496c8d9324bc9792c0db2364c9392d82b036cad9581e49607925b2b65⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 5,w 339,w 4,w 2],hints 0x75cd5dde3576d4d5e1a357626c4df83bc6aed7dafbae6beef1e235f632c65ba35f63cd5dad31e7e0c798f3bc6eec798f5d76e8c798f35f644d8db1b226c6c89913636c6c89913636bec899120763cc89913636aed91b24366c8f25e4b646c8c0f07b646bed91b2376682c7990320686c89923246aed95b2baf6caef1deb656cac1581b656bed95b2b7566ac798fb1f66ec8991b236c8d95b2bca⟩
]
def nb19 : Array Node := #[
⟨90,8,[w 0,w 1,w 6,w 71,w 3,w 23,w 5,w 4,w 2],hints 0x1d7357778d5dabb5f6beeb9afbbc7890d1abc346aec4d89b19632c79abb5a7e0c798f3bc6e8c798f35f570c798f2b76d4d5df83bc7e0ef1ba35f6e8d7d2d3024bec09bbb1e644d8db1b226c6c89913636bec89912086c6c899136363cc8991363644de9bd3226aed91b24366c8f25e4b646bed91b23766c935a6cb64682c79903206c933185b64686c89923246aed95b2baf6caef1deb656bed95b2b756cb3626b36566ac798fb1f6cb33a6636566ec8991b236c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 403,w 5,w 4,w 2],hints 0x75cd5dde357632dd1abb19620c658cb746aeeb9abbae7e0ef189b136bec65ba31963cd5dad31e6eec798f377632c798f36163cdddbbb1e644d8db1b226c6c8991363632c8991449644d8db1b2263cc89913636aed91b236c6c8f25e4b6467cc658db1b792d91b23c9682c7990320686c89923246aed95b2b6b6caef1deb65662c658d31a606d95b2b0566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 146,w 0,w 1,w 6,w 71,w 3,w 5,w 4,w 2],hints 0x1d7357778d5d8cbae6aec6588319778c79abb5a7e0c798f3bc632c798f4476d4d5df83bc7e0ef12db19610c65bbb1e644d8db1b226c6c8991363632c899144963cc8991363644de9bd3226aed91b24366c8f25e4b6467cc658db1b682c79903206c94a185b64686c89923246aed95b2baf6caef1deb65662c658d31a66ac798fb1f6cb4aa9436566ec8991b236c8d95b2bca6aeeb9abbae626c4dafb1956ec795c31e604be530af96c6c89b1b226c8f25b23c96cb359b2cd8⟩,
⟨90,9,[w 0,w 1,w 6,w 71,w 3,w 5,w 4,w 2],hints 0x612c4dd7313612ef1abb57612ef1d735d612c4dabb139c2c65abb19612d7dd735f9c2d7dabb5f612c65d73199c2d7d89b134c4c65de3199c2c6589b194c0d7dde35f612c795bb1e612c25abb57612c2584b5a56e95989b1356ec79de31e56ec7989b1e56eaddde3bc56e9118cb199c2c79afb1e9c2c798cb1e56eaddafb5f6135795bb6a9acc0dabb5756e979f83f0604be589b1356ebe5f83f0604add89b1356e971ba3749c2c218cb199c2c21ba374604add8cb196134bd84b779acc0d8f31e9aec89abb229aed8dd73639aed8dabb639aec89d73229aed8d89b139aec89de3229aec8989b229aed8dde3639af35d8cb199aec8a23b229aec898cb229ae82623c499aed8d8f31e9aec8a6bb229aec898f3229aed8e6bb639aec89823229aedea6bb7a9aede98237a9aec8a6bb229acc25abb579acd921a3649acd91abb649ad35a1a4369acd919db3b9acf2589b139acf259db159acd9189b159acf259f33e9acd918cb199acd919f31b9acf258cb1b9acd91a0b419ad3598f31e9acadda0b209acd918f3209acd926b3649ad35981b039acade6b30e9acd9181b649acf25a1b439acd91913229acd91a1b249acf25913249ad359abb579acd95d73659acd95abb659ad361d73af9acd9596b2d9ad36189b139ad35996b149acd9589b149ad35998b319acd958cb199acd9598b1a9ad3618cb1a9acd959ab359ad3618f31e9ad3599ab1f9acd958f31f9acd9581b659ad3626b3059ad35981b039acd966b3659ad3599bb379acd95913229acd959bb239ad35d913239ad359b23649acd95e4b659acd95b23659ad359e4bca⟩,
⟨90,9,[w 660,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x612c4df5313612ef1b536a612ef1f53bc612c4db5313ac8c65b5319612d7df535fac8d7db535f612c65f5319ac8d7d89b13572c65de319ac8c6589b19572d7dde35f612c2584b69612c25b536a612c795bb1e56eae189b1356ec79de31e56ec7989b1e56eaddde3bc56eae18cb19ac8c79afb1eac8c798cb1e56eaddafb5fabec89b5322abed8df5363abed8db5363abec89f5322abed8d89b13abec89de322abec8989b22abed8dde363abf57d8cb19abec8a23b22abec898cb22abeae623c49abed8d8f31eabec8aafb22abec898f322abed8eafb63abcc25c8b91abcd91b5364abcd91c8b64abd579b536cabcd919db3babcf2589b13abcf259db15abcd9189b15abcf259f33eabcd918cb19abcd919f31babcf258cb1babcd91a0b41abd5798f31eabcadda0b20abcd918f320abcf25a1b43abcd9191322abcd91a1b24abcf2591324abd579c0b81abcd95b5365abcd95c0b65abd581b536babcd9596b2dabd58189b13abd57996b14abcd9589b14abd57998b31abcd958cb19abcd9598b1aabd5818cb1aabcd959ab35abd5818f31eabd5799ab1fabcd958f31fabd5799bb37abcd9591322abcd959bb23abd57d91323abd579b2364abcd95e4b65abcd95b2365abd579e4bca6133595bb57abcc0db535756eaddde3bc56ebe589b1356ebe5de3bc56eae189b1356eaddafb5fac8c218cb19ac8c21afb5f56eae18cb1961340984b77abcc0d8f31eabf57db1b63abec1191322abec11b1b63abf57d91322abcc0db2364abd5795bb0aabd579b2364abcc0eaf303abd579b2b65abcc0eaf303abcc0db2b65abd57ab0305⟩,
⟨90,8,[w 0,w 1,w 6,w 328,w 3,w 23,w 5,w 4,w 2],hints 0x1d7357778d5dabb5f6beeb9afbbc7890d1abc346af0fdde4476beda9abb5a6b4dddde3c06eedd1afb616c2ddd5bab990ad5e42b57ab4ef12635fbc0c0d8f31e644d8db1b226c6c89913636bec899120a6c6c89913636c6c89913636c6c89913636aed91b236c6c8f25e4b646bed91b23766c97666a3646c8dddbcb646c933267b64686c89923246aed95b2b6b6caef1deb656bed95b2b756cb76eecb656cadddbc3656cb33a6636566ec8991b236c8d95b2bca⟩,
⟨90,8,[w 264,w 0,w 1,w 6,w 3,w 23,w 5,w 4,w 2],hints 0x1d7357778d5dabb5f6beeb9afbbc7890d1abc346af0fdde4476bec79abb6a63cfc18f31e778dd18f31e6beae58f2b7644d8db1b226c6c89913636bec899120b6c6c899136363cc89913636aed91b236c6c8f25e4b646bed91b23766c989297364682c7990320686c89923246aed95b2b6b6caef1deb656bed95b2b756cb8971236566ac798fb1f66ec8991b236c8d95b2bca6d4d5db53577e0ef1f83bc6e8d7dba35fc06c0dbbb1e6f4c89bd322998d918636499cd9666365⟩,
⟨90,6,[w 222,w 0,w 1,w 5,w 73,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f377632d7dafb19626c658cb5f63cc658f3616aed91b236c676c4d8ab15682c799032067cc658db1b6aed95b2b6b65ac4d8a31466ac798fb1f662c658d31a6c8d95b2bca644d8db1b22626c899136363cc8991363632c899120c644d0d92324644cdd91b23⟩,
⟨90,7,[w 222,w 0,w 1,w 3,w 39,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f868d5e1fb1388ec658f3576b4c7989b1e63cddd8cb1e63cd858f2c44cec79abb646c8db19db1362ac559f319636c6db22dac56d91a0b1e640c81abb656cadad96b13628c5198b19634c69b2deabd2d959ab1e63ec7db23656caf29913636c6c8989b22644d8d8cb226448358232263cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 68,w 0,w 1,w 6,w 73,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f377644d8db1b22626c899136363cc89913636aed91b236c676c4d8ab15682c7990320686c89923246aed95b2b6b65ac4d8a31466ac798fb1f66ec8991b236c8d95b2bca632d7dafb19626c658cb5f63cc658f361644c659120c632cf98db1b632cc58d31a⟩,
⟨90,7,[w 0,w 1,w 6,w 39,w 5,w 73,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f377632d7dafb19626c658cb5f63cc658f361874d5e23313c72c7934b19644d8db1b22626c899136363cc8991363632c899120e64499f0a3226aed91b236c676c4d8ab15682c799032067cc658db1b6c8ae30ab64686c89923246aed95b2b6b65ac4d8a31466ac798fb1f662c658d31a6caae709b6566ec8991b236c8d95b2bca⟩,
⟨90,6,[w 633,w 131,w 0,w 6,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f644d8db1b22626c8991363632c89914496aed95b2b6b65ac4d8a314662c658d31a66ec8991b2363cd5dad31e626c798f377632c798f361644c799136363ccd58fb1f6aed91b236c676c4d8ab1567cc658db1b686c89923246cad91b2bca682c7990320⟩,
⟨90,7,[w 131,w 0,w 1,w 6,w 39,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f868d5e1fb1388ec65913636c6c8989b22644d8d8cb2264483d912c4c74c89abb646c8db19db1362ac559f319636c6db226bc7ad91a1b22648c91abb656cadad96b13628c5198b19634c69b2aedc72d959bb22646c8db23656caf298f3576b4c7989b1e63cddd8cb1e63cd8709b1e644c799136363cd059032063ccd58fb1f⟩,
⟨90,7,[w 68,w 0,w 1,w 6,w 3,w 39,w 4,w 2],hints 0x189b576bac4e1935787ac4d8f3576b4c7989b1e63cddd8f4474d2c79913636c6c8989b22644d8d91447892c898f322644d8dabb646c8db19db1362ac55b2447c70d91a0b1e640c81a1b22648c91abb656cadad96b13628c51b2c47890d959ab1e63ec7d9bb22646c8db23656caf298cb5f6bec6589b19632d7d81b1963cc658f361644c659120d632cf98db1b632cc58d31a⟩,
⟨90,7,[w 69,w 0,w 1,w 6,w 3,w 39,w 5,w 2],hints 0x18cb5f6bec6618b5787ac658f3576b4c798cb1e63cd858f43f88cc79913636c6c898cb226448419143f886c898f322644d8dabb646c8db19f319636c6db243f882d91a0b1e640c81a1b22648c91abb656cadad98b19634c69b2c3f880d959ab1e63ec7d9bb22646c8db23656caf2989b576bac4d8cb13632d7d81b1363cc4d8f377644c4d91363626ced8ab15626cb58a314⟩,
⟨90,7,[w 67,w 0,w 1,w 6,w 3,w 39,w 5,w 4],hints 0x189b19632d7e18b13864c6589b1e63cddd8cb1e63cd858f434874c7989b22644d8d8cb2264484591434870c898f322644d8d9db1362ac559f319636c6db243486cd91a0b1e640c81a1b22648c9196b13628c5198b19634c69b2c3486ad959ab1e63ec7d9bb22646c8db23656caf29abb136bac4dafb196bec6581b576aec79ad31e6c6c89b1b226c8d5db236c6cad5db2b6b⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 39,w 5,w 4,w 2],hints 0x189bae626ef1abb57778eb9aeb136aec4d8cb57632d7dd735f6bed5dafb1975cc65afb13626c65de319632c4d8cb5f778d7f2d26f868c0dabb57c9a9ba1fb03626c4f1aa6d88ec0d8cb1963cda98f3776aed5dbbb6a6b4c79abb1e6eec4d89b1e778c798f31363cdddde3777f2c658cb1e6bec798f31963cfe5afb6163cae18f26c56eadd352b8570c798131e644d5d9136375cd8db1b576c6c89d73226c6c4d89b22778c8991313644d8dde363bd2c658cb22bd2c89913196453aaf4a12644c1191268bd2c36f4b04608c8af4b226c6c798f3227f2c899131e644d8dfcb639d6d5dabb646d4d91b23576c97a1b536c6c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c97a1b25e8606c0e775e860cd9181b646c8d05a0de863cc7a76341640d918f320792d0da1b64644c89b2343648f2591324bd0d5dabb656d4d95b2b576cb7a9b536b6cacb596dea626c4ef432d628d9589b14bd0cc598b65632c65b2b316357a98cb1a6cac0db2deabd0c16f4303606d96f43656cacd59adea63cc7af433563ed958f31fbd0cdd9bb65644c89b2b376477a591323bd0d91b2365792d95b2b646cb7a1e4bca⟩,
⟨90,7,[w 222,w 0,w 1,w 3,w 23,w 5,w 4,w 2],hints 0xeb9abbbc6aed5dafb5f75cd7dde3c4868d5e1a357626c4d8cb1963cd5dad31e6eec798f3776e8c798f3616eec798f3776aed91b236c6c8f25e4b646bed91b23766c8b6b15364682c79903206aed95b2b6b6caef1deb656bed95b2b756cb7aaf4b6566ac798fb1f6c8d95b2bca644d8db1b226c6c89913636bec89912136c6c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,6,[w 446,w 131,w 0,w 6,w 5,w 4,w 2],hints 0x626d5dde313632d7dafb19626c658cb5f648d8db1b24626c9192363632c91924496aed95b2b6b65ac4d8a314662c658d31a670c9192b25640d5dad320626c8190377632c8190361648c8192363640cd990b216aed91b236c6c8c4d8ab156bec658db1b6c6c91b23246cad91b2bca6c8c81bcb20⟩,
⟨90,7,[w 131,w 0,w 1,w 6,w 23,w 5,w 4,w 2],hints 0xeb9abbbc6aed5dafb5f75cd7dde3c4868d5e1a357626c4d8cb19644d8db1b226c6c89913636bec89912146c6c89913636aed91b236c6c8f25e4b646bed91b23766c89cb1e364686c89923246aed95b2b6b6caef1deb656bed95b2b756cabb71cb6566ec8991b236c8d95b2bca63cd5dad31e6eec798f3776e8c798f3616eec798f377644c799136363cd059032063ccd58fb1f⟩,
⟨90,7,[w 68,w 0,w 1,w 6,w 3,w 23,w 4,w 2],hints 0x1d7357778d5e1935788ed5d89b1363cd5dad31e6eec798f3776eec798f377644d8db1b226c6c89913636c6c899136363cc89913636aed91b236c6c8f25e4b646c911f1c364682c7990320686c89923246aed95b2b6b6caef1deb656cb11e2436566ac798fb1f66ec8991b236c8d95b2bca6aed7dafbae6beef1e235f632c6581b5f63cdd18f361644d7d912136c8d7db23766cad7db2b75⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 39,w 23,w 5,w 4,w 2],hints 0x1d7357778d5dabb5f6beeb9afbbc7889bdabceb626c4d8cb19868d5e9abbc4e8d7f3d30363cd5dad31e6eec798f3776e8c798f3616eec798f37763c9cd5cb1e644d8db1b226c6c89913636bec89912156c6c89913636449c666b2263cc89913636aed91b236c6c8f25e4b646bed91b23766c97a276b646c933267b64682c7990320686c89923246aed95b2b6b6caef1deb656bed95b2b756cb7aaf43656cb33a6636566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 67,w 0,w 1,w 6,w 3,w 5,w 9,w 4],hints 0x1de313626c658cb5f6330ca1a319626c798f37763cfe5fcb1e632c798f361626c89913636450d21c322632c899121663cc8991363676c4d8ab156c8f25e4b6467cc658db1b682c7990320686c899232465ac4d8a3146cb0d21ab65662c658d31a66ac798fb1f66ec8991b236c8d95b2bca6aec4daeb136aeeb981b576bec65afb196aec79ad31e6c6c89b1b226c8d5db236c6cad5db2b6b⟩,
⟨90,8,[w 67,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x189c34626ef275bbc7790d1de3134ecc4d8cc34632d7eb4b5f6bf0d1afb19ad2c65afb13626c65de319632c4d8cb5f778d7d8f48563cdde1a3776ef215bbb1e868c79bbb13626c79de31e63cc4d8f377778dddfcb19632c79afb1e63cc658f3f96bed859146d644d8e1a3636c71b5b1b22868c89b1b13626c89de322644c4d91363778d8f2db19632c8b2db22644c6591569cb685db1b1e63cc89fcb22644c79913637f2d8e75c5d8bad921a3646c9175b265a8690d9b233b676f2589b13792ced8ab64626c55e4b3e67cd918cb196c8cf98dbc9632c6db23416839698f31ead6d059036463cc81e4b43686d91913226c8d0d923c9644c932d44c898d961a3656cb131b2e5c8690d5b2b2d65b97189b13cb4cb58a365626c532d331662d958cb196cacc58d65c632c69b2b3566b9718f31ecb4cd58fb6563cc7f2d33766ed95913226cacdd91e5b644c8f2d3646c8d95e4b656cad91b2e5a792f2af426f6aec0e1a357cb0ef1de566626c4e833bc7797e189b13c8ad7dafd61632c6681b5f6bf7c98cb1956edddbbab863cc795c3776eec098f31ecb6d8db1b04644c89823636c796d91322606d91b265aad958f2d3646c8c0f2d303cb4d95b2b03cb4c0d81b656cb96b2e305⟩,
⟨90,7,[w 67,w 0,w 1,w 6,w 3,w 23,w 32,w 4],hints 0x6beef1e235f626c658cb5f868c65bbb1e63cddd8f35f6c2c798cb1e63cdddb1b22644d8d913636c6c898cb22644d8d8f322644d8db23c9792d91afb646c8dd99f319636c6da0b1e640c81a1b22648c91b2bbc77ad95afb656cadd598b19634c699ab1e63ec7d9bb22646c8db23656caf29de3ae778c21afb576beeb9dab196eec79bbb1e6c6c89b1b226c8eb9b23eb6caf2db2baf⟩,
⟨90,7,[w 67,w 0,w 1,w 6,w 3,w 23,w 5,w 9],hints 0x6beef1e235f626ef21a313632c658f3bc780c79ba31e63cd8589b1e63cddd913bc77cc89afb2264486189b22644d8d8f322644d8db23c9792d91afb646c8dd99db1362ac55a0b1e640c81a1b22648c91b2bbc77ad95afb656cadd596b13628c519ab1e63ec7d9bb22646c8db23656caf29abbae778d5dafb5b6bebe5aeb136aec79ad31e6c6c89b1b226c8d5db236c6cad5db2b6b⟩,
⟨90,8,[w 67,w 0,w 1,w 6,w 3,w 23,w 5,w 4,w 2],hints 0x21a3bc7789e61a35f6be9e1afbbc7893ae1a26f626c4d8cb1963cdddbbb1e6eec798f3776e8c798f3616eec798f377644d8db1b226c6c89913636bec89912196c6c899136363cc89913638bad91b24366c8f25e4b646bed91b23766c996ab6b64682c7990320686c8992324898d95b2c356caef1deb656bed95b2b756cb9732d36566ac798fb1f66ec8991b236c8d95b2bca6aed5dde58c778c21afd8b6bebe70f3036eec79bbb1e6c6c89b1b226c8c2db24cc6cb331b2cce⟩,
⟨90,7,[w 69,w 0,w 1,w 6,w 3,w 23,w 32,w 2],hints 0x6aed7d8cbae76ac658cb5f87ec658f3776eec798f35f6c2c798cb1e63cddd913636c6c89913636c6c898cb22644d8d8f322644d8dd73646c8fadafb646c8dd99f319636c6da0b1e640c81a1b22648c91e5b656caebdafb656cadd598b19634c699ab1e63ec7d9bb22646c8db23656caf29d73bc778c21e235f632c4d8cbbc63cddd8f377644d8d91363792d91e4b64778d95deb65⟩,
⟨90,6,[w 38,w 0,w 1,w 3,w 23,w 32,w 9],hints 0x1afbbc788d7d8cbbc76ac658cb5f6bac658f3bc780c798f35f6c2c798cb1e63cdddb23c9792d91afb646c8dd99f319636c6da0b1e640c81b2bbc77ad95afb656cadd598b19634c699ab1e63ec7db23656caf29df322644d8db1b22632c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 23,w 32,w 9],hints 0x6bec21afaf9778ef275308788d7dde35f632c218cb09778ef27530876ac65de319632be58cb096bed7d84ceb6bac65afb1963cfc18f3f9778ef1fcbf0780c79de31e63cdd18f3776bed7dbbb746c2c79afb1e6eec658cb1e56ec798f31963cddd5bb77644f699127c778ef345bda77cc89de322644d7d91363d10d8db1b5f6c6c8b443226c6c658cb22d16c8991319644d8f45b636c6c798f3227f2c899131e644d8dfcb636c8ef1b23c97e0f25e4bbc792d91f8364792d7dafb646e8d91b235f6c8f25ba3766c8cf99f68a632c6676b3e636d918cb1b6c8d05a0e8a63cc7a76341640d918f320792d0da1b64644c89b2343648f25913246caf3db2e8c778ef3453cf77ad95de365d14d7dafb656e8d95b2b5f6cba31ba3756cacc598e8c632c6745331634d958cb1a6cacd59ae8c63cc7b4533563ed958f31fd14cdd9bb65644c89b2b37647a2d91323d14d91b2365792d95b2b646cba29e4bca⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 23,w 32,w 9,w 4],hints 0x778ef1afaf96b6d7dafbaed3ad7d89b19632eb9dab19632d7f4b3196eec798f37763ceb9d931e63cd7db0b1e632c798f3776c6c8991363644eb9d8322644d8db1b22632c899136363cc89913636c8f25e4b646c8f25e4b646bed91b237667cc658db1b682c7990320686c89923246cba33453656caeb9d7b656bed95b2b75662c658d31a66ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 23,w 32,w 4,w 2],hints 0x9d6eb9d73bc9d6ef1de3ae7793ad3f27db16c21abb5f75cd7dafa7b6bebe5de3bc5f2b89e235f778d7d8ca78632c25d73ae6133addab1975cc66db308626c65de319632be58cb096bed7d84cebbaac65afb1963cfa98f37775cdddbbbea6eec79d731e6eefc1bbb1e778c798f3f063cdddde37763cdd18f3776bed7dbbb746c2c79afb1e6eec658cb1e56ec798f31963cddd5bb77644f5d9136375cd8db1bd76c6c89d73226c6f69b1b22778c89913da644d8dde363644d7d91363b14d8db1b5f6c6c8ac53226c6c658cb22b56c8991319644d8ed5b636c6c798f3227f2c899131e644d8dfcb639d6eb9d73647d4d91b23ae6c96a9f53eb6c8ef1b23c97e0f25e4bbc792d91f8364792d7dafb646e8d91b235f6c8f25ba3766c8cf99f5aa632c658633e636d918cb1b6c8d05a0daa63cc7985341640d918f320792d0da1b64644c89b2343648f2591324b54f2de5b6575cd95b2bcb6cb6b1d73af6caf3db2dac778ef2d53cf77ad95de365b54d7dafb656e8d95b2b5f6cb6b1ba3756cacc598dac632c66d5331634d958cb1a6cacd59adac63cc7ad533563ed958f31fb54cdd9bb65644c89b2b376476ad91323b54d91b2365792d95b2b646cb6a9e4bca⟩
]
def nb20 : Array Node := #[
⟨90,7,[w 38,w 0,w 1,w 3,w 23,w 5,w 9,w 2],hints 0x1d73576b6d7dafa7c6beef1e235f626d5daeb13626ef314313632c658f3576b4c798f3bc780c79ba31e63cd8589b1e63cdddabb646c8db1b23c9792d91afb646c8dd99db1362ac55a0b1e640c81abb656cadadb2bbc77ad95afb656cadd596b13628c519ab1e63ec7db23656caf29913636c6c89df3226bec899121b626c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 68,w 0,w 1,w 6,w 3,w 23,w 9,w 2],hints 0x75cd5d89b576bac4d89bbc88ec4d8f3576b4c798f3bc780c7989b1e63cddd913636c6c89913bc77cc8989b22644d8d8f322644d8dabb646c8db1b23c9792d919db1362ac55a0b1e640c81a1b22648c91abb656cadadb2bbc77ad9596b13628c519ab1e63ec7d9bb22646c8db23656caf29adb5f6bebe5e235f632c6589b5f63cdd18f361644d7d9121b6c8d7db23766cad7db2b75⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 23,w 5,w 9,w 2],hints 0xb18be5d73bc6aed5e753576b6d7e7535f6bed5dafceb9d49f5afb086bea05de3bc9d4c21e235f778d7d89a79626c25abb576133adaeb136aec4d89b08626c25de3bc9d4c22eeb13778c4ee6af9632c4dafb1963cda98f3776aed5dbbb6a6b4c79abb1e63cfc18f3f9778ef1fcbf0780c79de31e7f2dd1ba31e6bec798f37463cfe5afb616eec4d89b1e56ec798f31363cddd5bb77644d5d91363b78d8db1b576c6c8ade322644f6991280778ef2de3da77cc89de322b78d7dafb22b78c899135f6453aade21c6c6c4d89b22b78c8991313644d8ede3636c6c798f3227f2c899131e644d8dfcb639d6d5dabb646d4d91b23576c96edb536c6c8ef1b23c97e0f25e4bbc792d91f8364792d7dafb646e8d91b235f6c8f25ba3766c8ced9ddbb626c4e76b3b62ad9189b156c8d05a0dbb63cc7a76341640d918f320792d0da1b64644c89b2343648f2591324b76d5dabb656d4d95b2b576cb6f5b536b6caf3db2dbd778ef2ddbcf77ad95de365b76d7dafb656e8d95b2b5f6cb6f5ba3756cacb596dbd626c4eddb2d628d9589b146cacd59adbd63cc7addb3563ed958f31fb76cdd9bb65644c89b2b376476f191323b76d91b2365792d95b2b646cb6ede4bca⟩,
⟨90,7,[w 38,w 0,w 1,w 3,w 23,w 5,w 4,w 2],hints 0xeb9abbbc6aed5dafb5f75cd7dde3c4868d5e1a357626c4d8cb1963cd5dad31e6eec798f3776e8c798f3616eec798f3776aed91b236c6c8f25e4b646bed91b23766c931710b64682c79903206aed95b2b6b6caef1deb656bed95b2b756cb39e7336566ac798fb1f6c8d95b2bca644d8db1b226c6c89913636bec89912136c6c899136363cc8991363644d0d92324644cdd91b23⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 23,w 5,w 9,w 4,w 2],hints 0x17cb579d6eb9abbbc778d5dafb5f4fcd7d7ccea6be9d18435f4ecd5d84b57626c4efc67abbb7a18cb1963cd5dad31e6eec798f37763cfe5fcb1e6e8c798f3616eec798f377644d8db1b226c6c8991363644a0e66b226bec899121d6c6c899136363cc89913636aed91b236c6c8f25e4b646c8f25e4b646bed91b23766c939674364682c7990320686c89923246aed95b2b6b6cb6f6ddb656cb33a663656bed95b2b756cb39e72b6566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 77,w 0,w 1,w 6,w 3,w 23,w 5,w 2],hints 0x2b4c34868d7dd735f6bf0d1afceb75ceb989c34626c25d73ae6130d21a31375cc4f382f9632c4dafb1963cfa98f37775cdddbbbea6eec79d731e7f2dd1ba31e6bec798f37463cfe5afb616eec4d89b1e56ec798f31363cddd5bb77644f5d9136375cd8db1bd76c6c89d7322b1ad7dafb22b1ac899135f6455a6c6a1e6c6c4d89b22b1ac8991313644d8ec6b636c6c798f3227f2c899131e644d8dfcb639d6eb9d73647d4d91b23ae6c9631f53eb792d7dafb646e8d91b235f6c8f25ba3766c8ced9dd8c626c4eb6b3b62ad9189b156c8d05a0d8c63cc7ab5b41640d918f320792d0da1b64644c89b2343648f2591324b18f2de5b6575cd95b2bcb6cb639d73afb18d7dafb656e8d95b2b5f6cb639ba3756cacb596d8e626c4ec632d628d9589b146cacd59ad8e63cc7ac633563ed958f31fb18cdd9bb65644c89b2b3764763591323b18d91b2365792d95b2b646cb631e4bcab76be5abbbc75cd5dde35f6bec22b4bc4610d7dafbbc5f2ef283d6a87eef189b13778dddbbbf063cc79f83776eeef18f31e778d8db1bda644c89ed3636c6ef1913227e0d91b23bc792f25de3646c8fc1e4bc9778d95b2bcfb18ef5e7b656caef2c73bc⟩,
⟨90,9,[w 0,w 1,w 6,w 3,w 23,w 5,w 4,w 2],hints 0x5f2a15d73ae9d6ef1abb579d6ef1d73bc508a09abb57610c21abb57610d7dd735f610d7dabb5f6109fdd73ae610d7d8435f610be5de3bc610c21843c44f49de1a4349d6c25abb579d6c261a4344ea9c1abb5761156184313998c0dde3136114a17cb19998c0dafb19572c79b531e9d6dddabb579d6dddb535a4c0c79abb1e572dddf83775f2c79de31e5f2c79f831e49cdddde377610fe5ba374610c79afb1e610c79ba31e610fe5afb61572ddd5c3774ccc795bb1e572c795c31e4caddd5bb7799ac89abb2299ad8dd736399ad8dabb6399ac89d732299ad8ded36399ac89de32299ac89ed32299ad8dde36399b335afb5f99ac8a66b2299ac89afb2299ac2266a1f99ad8d8236399ac8a66b2299ac898232299ad8e66b6399ad8d8f31e99ac89fcb2299ac898f32299ad8dfcb63998c2dabb57998d91b5364998d91abb64999331b536c998d91de364998f25f83c9998f25de3c9998d91f8364998f25afb5f998d91ba364998d91afb64998f25ba376998d926636499933181b03998c3266306998d9181b64998d91a0b419993318f31e998c29a0b20998d918f320998f25a1b43998d9191322998d91a1b24998f2591324999331abb57998d95b5365998d95abb65999339b536b998d95e7b65999339de3bc999331e7bbd998d95de365999331afb5f998d95ba365998d95afb65999339ba375998d9581b6599933a6630599933181b03998d9666365998d959ab359993398f31e9993319ab1f998d958f31f9993319bb37998d9591322998d959bb2399933591323999331b2364998d95e4b65998d95b2365999331e4bca⟩,
⟨90,7,[w 229,w 0,w 1,w 3,w 5,w 4,w 2],hints 0x626eb989bbe6aed5ddf3ae6bac4dabb13632d5d8cc4975cd5224b576aec65d7319c50c4d89b1977cc658cb13633459df3c463cda98f3776aed5dbbb6a6b4c79abb1e6eec4d89b1e77cc798f31363cddddf3777f6c658cb1e892c798f31963cfee24bfba6cd5dabb646d4d91b23576c94d9b536c6c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c8d05a0ac363cc7b14b41640d918f320cc2d5dabb656d4d95b2b576cb989b536b6cacb596e62626c4f30b2d628d9589b14cc2cc598b65632c65b2b316359898cb1a6cacd59ae6263cc7b30b3563ed958f31fcc2d91b2365792d95b2b646cb989e4bca644d5d9136375cd8db1b576c6c89d73226c6c4d89b2277cc8991313644d8ddf363bd2c658cb22892c89913196458da24c496c6c798f3227f6c899131e644d8dfdb63644d9191343792d0da1b64648c89e4b24644d9591337cc2cdd9bb65646c8b31323⟩,
⟨90,7,[w 229,w 0,w 1,w 3,w 5,w 4,w 330,w 2],hints 0x75cd5d89b576bac4d89bbe77cc4d8cb546aec658cc49892c6589b19632ef98f3576b4c798f3fb7f6c7989b1e63cddd8cb1e63cfedabb646c8db1b23c9792d919db1362ac559f319636c6da0b1e640c81abb656cadadb2e62cc2d9596b13628c5198b19634c699ab1e63ec7db23656caf29913636c6c8982322626c8991363632c899144963cc8991363644d0d92324644cdd91b23⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 5,w 4,w 330,w 2],hints 0x2f92f975cc0dabb57626be589bbc6aed5dde5366bac4dabb1362797d89bbca68ef1de61d778c4e72b13632d5d8cc479d4d5223b576aec66753196335858cc47c6b11e23d036bec66f43199d4c4d89b19778c658cb13632be5de3bc63cda98f3776aed5dbbb6a6b4c79abb1e63cae18f3f956efe5fcab87f2c798131e6eec4d89b1e778c798f31363cdddde3777f2c658cb1e88ec798f31963cfe623bf9644d5d91363cc2d8db1b576c6c8b30b22644c1191288cc2a1f30b04608c8b30b226c6c4d89b22778c8991313644d8dde363cc2c658cb2288ec89913196453aa23c496c6c798f3227f2c899131e644d8dfcb63a6cd5dabb646d4d91b23576c9981b536c6c9981b23c9606f25e4e60792d9181b646c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c8d05a0e6063cc7a76341640d918f320792d0da1b64644c89b2343648f2591324cc0d5dabb656d4d95b2b576cb989b536b6cac0db2e62cc0c1730303606d97303656cacb596e62626c4f3032d628d9589b14cc0cc598b65632c65b2b316359898cb1a6cacd59ae6263cc7b3033563ed958f31fcc0cdd9bb65644c89b2b3764798591323cc0d91b2365792d95b2b646cb981e4bca⟩,
⟨90,7,[w 38,w 146,w 0,w 1,w 3,w 5,w 9,w 2],hints 0x75cd5d8cc4964cc658cbbc892c658f3576b4c798f3bc780c798cb1e63cfedabb646c8db1b23c9792d919f319636c6da0b1e640c81abb656cadadb2bbc77ad9598b19634c699ab1e63ec7db23656caf2989b5d6aec4e1fb136bec65bbb1e626c798ab15676c4d8a31465ac4d913636c6c89df322632c899144963cc8991363644d0d92324644cdd91b23644d8d89b22⟩,
⟨90,8,[w 146,w 0,w 1,w 6,w 3,w 5,w 9,w 2],hints 0x3382f975cef1abb57632d5d8cc479d511e23b5764cc6675319632c218cc47778ef223b0888ec65de31963cda98f3776aed5dbbb6a6b4c79abb1e63cfc18f3f9778ef1fcbf0780c79de31e7f2c658cb1e88ec798f31963cfe623bf9644d5d91363b9cd8db1b576c6c8ae7322644f699128a778ef2e73da77cc89de322b9cc658cb2288ec89913196453aa23c496c6c798f3227f2c899131e644d8dfcb63a6cd5dabb646d4d91b23576c9735b536c6c8ef1b23c97e0f25e4bbc792d91f8364792cf99f364632c65b233e636f258cb1b6c8d05a0dcd63cc7a76341640d918f320792d0da1b64644c89b2343648f2591324b9ad5dabb656d4d95b2b576cb73db536b6caf3db2dcf778ef2e6bcf77ad95de365b9acc598b65632c65b2b3163573d8cb1a6cacd59adcf63cc7ae6b3563ed958f31fb9acdd9bb65644c89b2b3764773991323b9ad91b2365792d95b2b646cb735e4bca626d5d89b09a6cd7584b576aec4d7cb13a114d61fb13778c4eddaf96bec4d8cb1956edddbbb1363cc7989b77626be58f31eb9cd8db1b13644c8989b6362773991322626d918ab3b792c559db64676c4de4b13626d958a32db9ac5196b6565ac4ee7b13⟩,
⟨90,9,[w 146,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x5f2be5d73aea6cef1abb57a6cef1d73bc5f2a2dabb57610c65abb1961111dd73ae61111dabb57610c65d7319610c2184310610c6584319610be5de3bc572c79b531ea6cdddabb57a6cdddb535a4c4c79abb1e5f2dddf83775f2c79de31e5f2c79f831e5f2dddde377610fe58cb19610c7a23b1e610c798cb1e610fe623bf9a52c89abb22a52d8dd7363a52d8dabb63a52c89d7322a52d8ded363a52c89de322a52c89ed322a52d8dde363a534a58cb19a52c8a23b22a52c898cb22a52c2223c49a52d8d8f31ea52c89fcb22a52c898f322a52d8dfcb63a50c2dabb57a50d91b5364a50d91abb64a514a1b536ca50d91de364a50f25f83c9a50f25de3c9a50d91f8364a50f259f33ea50d918cb19a50d919f31ba50f258cb1ba50d91a0b41a514a18f31ea50c29a0b20a50d918f320a50f25a1b43a50d9191322a50d91a1b24a50f2591324a514a1abb57a50d95b5365a50d95abb65a514a9b536ba50d95e7b65a514a9de3bca514a1e7bbda50d95de365a514a198b31a50d958cb19a50d9598b1aa514a98cb1aa50d959ab35a514a98f31ea514a19ab1fa50d958f31fa514a19bb37a50d9591322a50d959bb23a514a591323a514a1b2364a50d95e4b65a50d95b2365a514a1e4bca5f2a25abb57a6cc25d73aea6cc25abb575f2be5d73ae6113f984313a50c0dde3136113317cb5fa50c0d8cb195f2addbbb775f2be58f31e5f2ae1bbb775f2be58f31ea534a5b1b63a52c1191322a52c11b1b63a534a591322a50c0db2364a514a1e4bc9a514a1b2364a50c0de4bc9a514a1b2b65a50c0e94303a50c0db2b65a514a295305⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 39,w 32,w 5,w 4,w 2],hints 0x189bbc778c4d8cbae76ac4d8cb19778d5daba6e626b89afb19ad2eba1fb13a6cc66f930363cdddbbb1e626c798f377632c798f3f963cdddbbb1e63cadd5cb1e644d8db1b22626c8991363632c8991220644d8db1b22644c366f32263cc899136375cd91b23eb676c4d8ab1567cc658db1b792d91b23c96c937670364682c7990320686c8992324796d95b2baf65ac4d8a314662c658d31abd0d95b2dea6cb37e6eb6566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 0,w 1,w 6,w 3,w 32,w 5,w 9,w 179],hints 0x1de313626c658cb09632eb9dab196aec4daebae87ed75adb19626c798f2b763ceb9d931e632c798f3f963cd7593b1e626c899130f644eb9d8322632c8991221644d8db1b2263cc8991363676c4d8ab156c8f25e4b6467cc658db1b6bad91b23c9682c7990320686c899232465ac4d8a3146caeb9d7b65662c658d31a6bad95b2ea866ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 32,w 5,w 4,w 179,w 2],hints 0x1d75b575cc21d743f75ca3989b13632eb9dadb6632c6584c3f632c657143475d93581c3f5f2b8a23b1963cdddbbb1e572c798f2b76eec798f377632c798f3f963cdddbbb1e644d8db1b229bcc899130f6c6c8991363632c8991222644d8db1b2263cc899136375cd91b23eb618d91b24dd6c8f25e4b6467cc658db1b792d91b23c9682c7990320686c8992324796d95b2baf9bad95b2cdf6cb0fe20365662c658d31ac32d95b2e1a66ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 214,w 69,w 0,w 1,w 6,w 3,w 5,w 2],hints 0x18cbae76ac658f3776eec798cb1e63cfe5913636c6c898cb226450f98f322644d8dd73646c8fad9f319636c6da0b1e640c81a1b22648c91e5b656caebd98b19634c699ab1e63ec7d9bb22646c8db23656caf2989bbc778c4d8cb13632ef18f31363cddd91313644d8d89b3b62ac5589b2d628c51abb576bec65bbb1e6eec79b1b226c6c89b23c96c8f25b2c406cb0fd71313⟩,
⟨90,8,[w 214,w 0,w 1,w 6,w 3,w 32,w 5,w 4,w 2],hints 0x189bbc778c4d8cbae76ac4d8cb197790d1d72905f2c4e23b1963cdddbbb1e626c798f377632c798f3f963cdddbbb1e644d8db1b22626c8991363632c8991223644d8db1b2263cc899136375cd91b23eb676c4d8ab1567cc658db1b792d91b23c9682c7990320686c8992324796d95b2baf65ac4d8a314662c658d31abe4d95b2df366ac798fb1f66ec8991b236c8d95b2bca9d4eba1fb139d6c66f43036eec79bbb1e6c6c89b1b226c8f25b23c96cb375b2cdf⟩,
⟨90,8,[w 69,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x2b53ae75d0fdabb5787eeb9d756a6aed5d8cb57632d7dd735f6bed5dafb1975cc65afc3f6bec669ab196330fd8cb5fa6ad7d8f36a63cdddabb576eeda9ad31e6aec79bbc866eec7a1fb1e63d2198f37787edddfcb19632c79afb1e63cc658f3f96bed8591357644d8dd73636c6d5db1b2275cc89b1c6f6c6c8a1fb226451bd9136387ed8f27319632c8b27322644c6591535c9c891b1b1e63cc89fcb22644c79913637f2d8eb53576aed91b53646c8d5db264d6d4db1b24616c8f261fbc9793185e4b6487ed91e4b3e67cd918cb196c8cf98dbc9632c6db23416839358f31ea6ed059036463cc81e4b43686d91913226c8d0d923c9644c9326b576aed95b53656cad5db2e4f6d4dadb2c526cb93e1fc3fc9b14a2036587ed9726b31662d958cb196cacc58d64f632c69b2b3566b93d8f31ec9acd58fb6563cc7f26b3766ed95913226cacdd91e4e644c8f26b646c8d95e4b656cad91b2e4d792f2b34bae75d4d1abb57a0ceb9d75f86aed5ef426e626c0e1fb13c84c658cd586bed7e7f3196339e9afb5f56ec798f2b86eeddd5c31e63caddbbb77c9cc89913046c6d8d82322645939b1b63606f25e4e4d6c8d9326bc9792c0db2364c9b93d82b036cad9581e4d607935b2b65⟩,
⟨90,7,[w 69,w 0,w 1,w 6,w 3,w 32,w 5,w 9],hints 0x632eb9dab196aeeba1fb576bec658f3ae764c798cb1e63cfe58f3576b4c79913ae760c898cb22644895913636c6c898f322644d8db23c9792d919f319636c6dabb646c8db1a0b1e640c81a1b22648c91b2bae75ed9598b19634c69abb656cadad9ab1e63ec7d9bb22646c8db23656caf2989bbc75cc4d8cb13632c25aeb1363cc4d8f377644c4d91363626ced8ab15626cb58a314⟩,
⟨90,8,[w 69,w 0,w 1,w 6,w 3,w 32,w 5,w 4,w 2],hints 0x1d743f75ca4d8cbae76b0fd8cb194f6d5daba9087e9b9afb1963cdddbbb1e6eec798f377632c798f3f963cdddbbb1e644d8db1b226c6c8991363632c8991226644d8db1b2263cc899136375cd91b23eb6c8f25e4b6467cc658db1b792d91b23c9682c7990320686c8992324796d95b2baf6cb0fe20365662c658d31ac9ad95b2e4f66ac798fb1f66ec8991b236c8d95b2bca75d6d5d7308626c4d8cdb6632c270cb0363cddd8f377644d8d91363792d91e4b649bed966eb65⟩,
⟨90,7,[w 38,w 0,w 1,w 3,w 32,w 5,w 9,w 4],hints 0x1de313626c658ca7c632eb9dab196aec4daeb136aeebb143576bec6589b1e63cddd8f3ae764c798cb1e63cfed8f3576b4c799db1362ac55b23c9792d919f319636c6dabb646c8db1a0b1e640c8196b13628c51b2bae75ed9598b19634c69abb656cadad9ab1e63ec7db23656caf2989b22644d8dd8322632c8991228644d8db1b2263cc8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 68,w 0,w 1,w 6,w 3,w 32,w 9,w 4],hints 0x778c4dabb136bac4dabbae88ed5d89b1e63cddd8f3ae764c798f3576b4c7989b22644d8d913ae760c89913636c6c898f322644d8d9db1362ac55b23c9792d91abb646c8db1a0b1e640c81a1b22648c9196b13628c51b2bae75ed95abb656cadad9ab1e63ec7d9bb22646c8db23656caf2989b19632c25dab19632d7dabb1963cc658f3f9644c6591228632cf98db1b632cc58d31a⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 32,w 5,w 9,w 4],hints 0xb6ac25de3ae626c4e75313626c6675319632c4d8ca7e9d49f58cb08632a59d73ae9d4c21dab1975cc65aba936aebe589b135f2a39aeb57626c4dabb086aebe5d73ae9d4c22f835775cd5ee83096bed5d8cb196eec4d89b1e56ec798f31363cddd5bb7763cfa98f3f975ceb9fcbea764c79d731e7f2c658cb1e9d4c798f31963cfe55bbf963cda98f3776aed5dbbb6a6b4c79abb1e6c6c4d89b22b80c8991313644d8ee0363644f5d9129575cebae03d7760c89d7322b80c658cb22b80c89913196453aae0229644d5d91363b80d8db1b576c6c8ae03226c6c798f3227f2c899131e644d8dfcb636c8ced9dbc9626c4de4b3b62ad9189b156c8eb9b23c97d4f25e4bae792d91f5364792cf99f364632c65b233e636f258cb1b792d5dabb646d4d91b23576c8f25b536c6c8d05a0dbf63cc7a76341640d918f320792d0da1b64644c89b2343648f25913246cacb596dc1626c4edfb2d628d9589b146caf2db2dc175cebadfbcb75ed95d7365b7ecc598b65632c65b2b316357058cb1ab7ed5dabb656d4d95b2b576cb705b536b6cacd59adc163cc7adfb3563ed958f31fb7ecdd9bb65644c89b2b3764770191323b7ed91b2365792d95b2b646cb6fde4bca⟩,
⟨90,9,[w 0,w 1,w 6,w 3,w 32,w 5,w 4,w 2],hints 0x612c4dd7313612ef184bbc612ef1d73bc612c4d4bb13610c6584319610c25d73ae610c21843b5610c2189b13610c65de319610c6589b196109fdde3bc611585843579bac0dd7357528a4a1fc3f522be589b1351ebe61fc3f51a9c189b136114c184b5f9bac0d8cb19612c79f531e612dddd7377612dddf5377612c79d731e572ddd89b1356ec79de31e572c7989b1e56edddde377610fe58cb19610c798431e610c798cb1e610fe55bbf9572c795c31e56eddd5bb77572ddd5c37756ec795bb1e9bcc89ebb229bcd8dd73639bcd8debb639bcc89d73229bcd8d89b139bcc89de3229bcc8989b229bcd8dde3639bd3798cb199bcc8a6f3229bcc898cb229bcc226f22a9bcc89823229bcd8e6f3639bcd8d823639bcc8a6f3229bcd8d8f31e9bcc89fcb229bcc898f3229bcd8dfcb639bac25d73ae9bad91f53649bad91d73649bb375f53eb9bad919db3b9baf2589b139baf259db159bad9189b159baf259f33e9bad918cb199bad919f31b9baf258cb1b9baf266ebc99bad9181b649bad926eb649baf2581bc99bad91a0b419bb3758f31e9bac29a0b209bad918f3209baf25a1b439bad91913229bad91a1b249baf25913249bb375e5bcb9bad95d73659bad95e5b659bb37dd73af9bad9596b2d9bb37d89b139bb37596b149bad9589b149bb37598b319bad958cb199bad9598b1a9bb37d8cb1a9bb37581b039bad966eb659bad9581b659bb37e6eb059bad959ab359bb37d8f31e9bb3759ab1f9bad958f31f9bb3759bb379bad95913229bad959bb239bb379913239bb375b23649bad95e4b659bad95b23659bb375e4bca⟩,
⟨90,7,[w 38,w 0,w 1,w 3,w 413,w 5,w 4,w 2],hints 0xc4dabb5d626c65afb5f632c4d8cb196bed5dd735775cc4dde313778c6624b19892c79abb5a63cc4d8f31e6eec658f31e6c2fed8f3576c8d91b633b626c558ab3e632c6d8dbc96c8d91e4b4163cc81903576cad95b5b2d626c518a331632c698d4e66cad9673b3563cc7d8fb646cad95e53226f4d5d91313644c89bd319644c8a24b63644c7991366644d0d92324644cdd91b23⟩,
⟨90,7,[w 60,w 38,w 0,w 1,w 3,w 5,w 4,w 2],hints 0xc4dabb5d626d5dd735776ac4dde313788c79abb5a63cc4d8f31e6eefed8f31e7f6d5db23646d8ced89b1562af25b2364792d058f320640d5db2b656d6cb589b14629165b2b65894cd58f31f63ed91b2b65794d5dd7357760c4dde31377c8be24e2863cfed8f3fb6c8f25b23c96cb8d9b2e376aeeb9abbae626ef189bbc632c658f3fb63cfedb23c96c8f25b2ce66cb39d91322⟩,
⟨90,6,[w 340,w 0,w 3,w 74,w 5,w 4,w 2],hints 0x62ad5daeb15636d7dafb1b62ac6d8db5f648d8db1b246c6c9192315892c918f3576eec798ab1e63cddd8db1e63cd7d92363648c79abb656cadb59731562cc599931b638c7192b25670c919ab1e63ec7dabb646c8db1b2315792c55afb1b6c8c6db23246c6c91903206cad91b2bca⟩,
⟨90,5,[w 316,w 299,w 0,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f6aed95b2b6b65ac4d8a314662c658d31a648d5dad324626c919237c632c9192361648ce192b256b0d91b236c676c4d8ab1567cc658db1b6cad91b2bca686c9190324⟩,
⟨90,6,[w 316,w 0,w 3,w 74,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f648d5dbe3246f8c9192313892c918f3576b4c7989b1e63cddd8cb1e63cd859229c648c79abb656cadad96b13628c5198b19634c6992b25670c919ab1e63ec7dabb646c8db19db1362ac559f319636c6da1b24682c79903206cad91b2bca⟩,
⟨90,6,[w 0,w 1,w 74,w 5,w 199,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f377632d7dafb19626c658cb5f63cc658f361644d5dbd3226f4c89913136c6c89173226aed91b236c676c4d8ab15682c799032067cc658db1b648c91a1b226aed95b2b6b65ac4d8a31466ac798fb1f662c658d31a646c8d9bb226c8d95b2bca⟩,
⟨90,6,[w 299,w 0,w 1,w 74,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f874d8db1b586c6c4e23313892c65abb646c8db19db1362ac559f319636c6db229c6c6d91abb656cadad96b13628c5198b19634c69b2aed6c6d95b23656caf298f3576b4c7989b1e63cddd8cb1e63cd859132263cd059032063ccd58fb1f⟩
]
def nb21 : Array Node := #[
⟨90,7,[w 0,w 1,w 3,w 74,w 5,w 4,w 2],hints 0x189bb0626ef9abb5777cec1aeb136aec4d8cb57632d7dd835f6bed5dafb19760c65afb13626c65df319632c4d8cb5f77cd7d91434644d8dabb636c70d1b1b226aec89b1c3f6c6c8989b226450fd91363626c4f1b22f892c898cb2263cda98f3776aed5dbbb6a6b4c79abb1e6eec4d89b1e77cc798f31363cddddf3777f6c658cb1e6bec798f31963cfedafb6163cc899129f6c6d8d4f322644c79b1b1e9d6d5dabb646d4d91b23576c93adb536c6c8ced9dbc9626c4de4b3b62ad9189b15792cf99f364632c65b233e636f258cb1b6c8d0d9229d644c9315b43686d91913226c8d05a0a9b63cc7b14b41640d918f320bd2d5dabb656d4d95b2b576cb7a9b536b6cacb596dea626c4ef4b2d628d9589b14bd2cc598b65632c65b2b316357a98cb1a6cacdd91dea644c8ef4b3766ed95913226cacd59adea63cc7af4b3563ed958f31fbd2d91b2365792d95b2b646cb7a9e4bca⟩,
⟨90,6,[w 38,w 0,w 1,w 5,w 199,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f377632d7dafb19626c658cb5f63cc658f3616aed91b236c676c4d8ab15682c799032067cc658db1b6aed95b2b6b65ac4d8a31466ac798fb1f662c658d31a6c8d95b2bca644de9abb22626c899137a63cc8991363632c899122e644d0d92324644cdd91b23⟩,
⟨90,7,[w 38,w 0,w 1,w 3,w 74,w 5,w 4,w 2],hints 0xc4dabb5d626c65afb5f632c4d8cb196bf0d1abc346af0fd89c3f6271258cb1e6aed698f31363cc79bbb1963cc79b0b1e56ea858f3576c8d91b633b626c558ab3e632c6d8db6498b885b234163cc81903576cad95b5b2d626c518a331632c698d3659cf399b2b3563cc7d8fb646cad95e535775cd5dd8313778c4ddf3186328bd9132263cfed8f3fb6c8f25b23c96cb7a5b2dea⟩,
⟨90,8,[w 38,w 0,w 1,w 3,w 5,w 4,w 2],hints 0x612c4dd7313612ef1abb57612ef1d735dc40c4dabb13c50c65abb19612d7dd735fc50d7dabb5f612c65d7319c50d7d89b13a2cc65de319c50c6589b19506d7dde35f612c79b531e612dddabb57612dddb535a612c79abb1e4aeddd89b13a2cc79de31ea2cc7989b1e56edddde37748cfed8cb19c50c79afb1ec50c798cb1e56efedafb61c40c25abb57612d91b5364c40d91abb64613881b536cc40d919db3ba2cf2589b13c40f259db1598ad9189b15c40f259f33ec42d918cb19c40d919f31bc56f258cb1bc40d91a0b4198b8818f31ec4073da0b2098ad918f3209cd881abb57c40d95b53659ccd95abb65c4139db536b9ccd9596b2dc4139d89b139cd88196b14c40d9589b149cd88198b31c40d958cb199ccd9598b1ac4139d8cb1a9ccd959ab35c4139d8f31e9cd8819ab1fc40d958f31f9cd881b23649ccd95e4b659ccd95b23659cd881e4bca9ccc89abb229ccd8dd73639ccd8dabb63612c89d73229ccd8d89b139ccc89de3229ccc8989b22612d8dde363544a818cb19c50c8a24b22c50c898cb225348c624c4956ed8d8f31ec4ec89fdb22532c898f32256ed8dfdb6398ac89b2322c40d0de4b43c40d0db232498ac89e4b24c40c89b2b229cccdf103379cccddb2b23c40c8a73b23⟩,
⟨90,6,[w 68,w 0,w 1,w 3,w 74,w 4,w 2],hints 0x626d5daeb13644d8db1b226c6c899131363cd5dad31e626c798f377644d8d9131e6aed91b236c676c4d8ab15648c91a1b22682c79903206aed95b2b6b65ac4d8a314646c8d9bb2266ac798fb1f6c8d95b2bca632d7dafb19626c658cb5f6451259131963cc658f361632cf98db1b632cc58d31a⟩,
⟨90,7,[w 0,w 1,w 3,w 74,w 5,w 9,w 4,w 2],hints 0x3136aed75d835777cc4d8cb5f6bec6589b19632d7d8caa4c50c65913636c6c89b1b22644c4d913049ccc8a24b2263cd5dad31e626c798f37763cfedfdb1e632c798f361644d8d9131e6aed91b236c676c4d8ab156c8f25e4b6467cc658db1b648c91a1b22682c79903206aed95b2b6b65ac4d8a3146cb7aaf4b65662c658d31a646c8d9bb2266ac798fb1f6c8d95b2bca⟩,
⟨90,7,[w 38,w 0,w 1,w 3,w 5,w 4,w 156,w 2],hints 0x1b53576d4d5d89b576bac4dde313626c258cb5f6bec65afb19632d7d89b19632d7db53576d4d5d8f31e626fed89bc0632d7d8cb5f6aed91b236c6c8f25e4b64676c4d8ab1567cc658db1b6c8fece83646aed95b2b6b6cb39e7336565ac4d8a314662c658d31a6cafedfe3656c8d95b2bca644d8db1b226c6c8991363626c8991363632c89914496c6c8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 38,w 343,w 0,w 1,w 3,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f63cd5dad31e626c798f377632c798f3616aed91b236c676c4d8ab1567cc658db1b682c79903206aed95b2b6b65ac4d8a314662c658d31a66ac798fb1f6c8d95b2bca75cd5dde313892c6624b197f6c79e4b64792d9273b659ccd95913636c6c8989b22644d8d8cb226451258f322644d8d91343648c9191337646c8ef3322⟩,
⟨90,6,[w 38,w 0,w 1,w 5,w 73,w 4,w 2],hints 0x626d5daeb1363cd5dad31e626c798f377632d7dafb19626c658cb5f63cc658f3616aed91b236c676c4d8ab15682c799032067cc658db1b6aed95b2b6b65ac4d8a31466ac798fb1f662c658d31a6c8d95b2bca644d8db1b22626c899136363cc8991363632c899120c644d0d92324644cdd91b23⟩,
⟨90,7,[w 38,w 0,w 1,w 3,w 39,w 5,w 4,w 2],hints 0x626d5daeb13632d7dafb19626c658cb5f868d5e1fb13892c658f3576b4c7989b1e63cddd8cb1e63cd858f2b7550c79abb646c8db19db1362ac559f319636c6db24c5c42d91a0b1e640c81abb656cadad96b13628c5198b19634c69b2ce79ccd959ab1e63ec7db23656caf29913636c6c8989b22644d8d8cb22644836fcb2263cc8991363644d0d92324644cdd91b23⟩,
⟨90,7,[w 38,w 68,w 0,w 1,w 3,w 5,w 4,w 2],hints 0x189b576bac4dabbae6aeeb989bbc626ef18f3576b4c7989b1e63cdddfdb1e63cfedabb646c8db19db1362ac55e4b646c8f25a0b1e640c81abb656cadad96b13628c522cb656cb1299ab1e63ec7db23656caf29abbae6aeeb989bbc626ef18cb1963cfed8f3fb6c8f25b23c96cb399b2ce7644d8db1b22626c8991363548c899144963cc8991363644d0d92324644cdd91b23608c8991636⟩,
⟨90,8,[w 38,w 0,w 1,w 3,w 5,w 9,w 4,w 2],hints 0xc4e8b313612d5dabb09612d7584d1675d399abb57612c25de4e6626c4d8cb57632d7d84b5f6bed5dafb1952ac65afb13626c6545319632c4d8cb5f500d7d8ce28633125554498938a224b19552c658f36a63cdddabb576eeda9ad31e6aec79bbb13626c795bb1e63cc4d8f37756eddd8f2a763cfed5bbfb7f6a99fdb1e56ec79fdb19632c79afb1e63cc658f3fb6bed8584b576aed91b53646c8d5db26206d4db1b233b676f2589b13792ced8ab64626c55b26206c8f2662bc9793881e4b6498ad91e4b3e67cd918cb196c8cf98dbc9632c6db23416838818f31e3a2d059036463cc83103576aed95b53656cad5db2ce76d4dadb2b2d65b39d89b13c40cb58a365626c51b2ce66cb39f104e7c4139b10365c40d9710331662d958cb196cacc58d4e7632c69b2b3566b39d8f31ec40cd58fb6563cc7f103646c8d95e4b656cad91b2e20792f2991357644d8e733636c6d5db1b22a2cc89b1b13626c8a73322644c4d91363612d8f014e6c04c8a7332254ac658cb22892c89913196448ce24c496c6c798f3227f6c899131e644d8dfdb63644d9191343792d0da1b64648c89e4b24644d9591337c40cdd9bb65646c8a73b23⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 5,w 9,w 4,w 156,w 2],hints 0x1b53576d4d5d89b576bb73189b13612fa9abe26606fc189b196bed7d8cb5f632c65afb13632c65afb1988f11d8cb6a6aeda9abb1e63cc4dfcb1356eae1fcab7632d7d8cb5f644d8db1b226c6c8991363626c8991363644a9b02b22632c89914496c6c89913636aed91b236c6c8f25e4b64676c4d8ab156c8f25e4b6467cc658db1b6c8fe4e9364686c89923246aed95b2b6b6cb39e72b6565ac4d8a3146cb81b02365662c658d31a6cafe5fd36566ec8991b236c8d95b2bca⟩,
⟨90,8,[w 343,w 0,w 1,w 6,w 3,w 5,w 9,w 4,w 2],hints 0x189b576bafa9abbf0626c65afb5f632c4d8cb196bec6623c47632c79abb5a63cc4d8f31e6eeadd5c31e632c798f361644d8db1b22626c8991363644a9efb322632c899144963cc89913636aed91b236c676c4d8ab156c8f25e4b6467cc658db1b682c7990320686c89923246aed95b2b6b65ac4d8a3146cb7defab65662c658d31a66ac798fb1f66ec8991b236c8d95b2bca4a8d5e71313bcac0e23b1988ec65fcb1e9d2c8a73322792d91e4b649ced9672b65⟩,
⟨90,7,[w 0,w 1,w 6,w 5,w 73,w 9,w 4,w 2],hints 0xc4dabb5d75cd5dde31363cd5dad31e626c798f37763cfe5fcb1e632d7dafb19626c658cb5f6329a709b1963cc658f361644d8db1b22626c8991363644aa30a32263cc8991363632c89912346aed91b236c676c4d8ab156c8f25e4b64682c799032067cc658db1b686c89923246aed95b2b6b65ac4d8a3146caae709b6566ac798fb1f662c658d31a66ec8991b236c8d95b2bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 39,w 5,w 9,w 4,w 2],hints 0x189b576baeb9abbbc626c65afb5f632c4d8cb196bec6536cea4ecd5eb5313bf0c0e23b1963cd5dad31e626c798f37763cfe5fcb1e632c798f36163cadd5731e644d8db1b22626c8991363644aa6f4b22632c8991235644c367332263cc89913636aed91b236c676c4d8ab156c8f25e4b6467cc658db1b6c939674364682c7990320686c89923246aed95b2b6b65ac4d8a3146cb7aaf4365662c658d31a6cb39e72b6566ac798fb1f66ec8991b236c8d95b2bca⟩,
⟨90,7,[w 60,w 68,w 0,w 1,w 3,w 5,w 4,w 2],hints 0x189b576bac4dabbb06aeec189bbe626ef98f3576b4c7989b1e63cdddfdb1e63cfedabb646c8db19db1362ac55e4b646c8f25a0b1e640c81abb656cadad96b13628c522cb656cb1299ab1e63ec7db23656caf29abbb06aeec189bbe626ef906c4963cfed8f3fb6c8f25b23c96cb8d9b2e37644d8db1b22626c8991363548c898f322644d8d91343648c9191337646c8d82322⟩,
⟨90,8,[w 68,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x189bae626ef1abb57778eb9aeb136aec4e753576af11dd73ae88ed5dabd3675ceba7531362711dde3bc88ec4d89a74778ef18f36a63cdddabb576eeda9ad31e6aec79bbb13626c79de31e63cc4d8f377778dddfca477f2c7a23b1e63d3a98f3f988efe591357644d8dd73636c6d5db1b2275cc89b1b13626c89de322644c4d91363778d8f1b4748e8c8a23b226451d1914ea88f125b1b1e63cc89fcb22644c79913637f2d8e9b3576aed91b53646c8d5db26356d4db1b233b676f2589b13792ced8ab64626c55e4e35792d9223b646c98d5b23c988ef25b23416838d58f31e9d8d059036463cc81e4b43686d91913226c8d0d923c9644c931ab576aed95b53656cad5db2e376d4dadb2b2d65b8dd89b13c6acb58a365626c531ac588b0d9623b656cb161b2e3788f121b2b3566b8dd8f31ec6acd58fb6563cc7f1ab3766ed95913226cacdd91e36644c8f1ab646c8d95e4b656cad91b2e35792f2b303576af4c1d73aea06d5dabdf275cebb2a3136274a1de3bc9fcc4d89e7a778ef2f426d632c0e23b1956ec798f2b87f2fe55c31e63caddfcbf9c6cc8991304c6cc11823226458d958231606d91b2635792f271ab646c8c0de4bc9c6ad95b2b03c6ac0d81b656cb8d71bb05⟩,
⟨90,8,[w 68,w 0,w 1,w 6,w 3,w 5,w 9,w 4,w 2],hints 0x189b576baeb9abbbc626d5e23b5752cc4e23b135033aa23a6d63cd5dad31e626c798f37763cfe5fcb1e7f2c798f3f9644d8db1b22626c8991363644aab1b3228e8c899144963cc89913636aed91b236c676c4d8ab156c8f25e4b64792d91b23c9682c7990320686c89923246aed95b2b6b65ac4d8a3146cb8df1ab658b0d95b2c4866ac798fb1f66ec8991b236c8d95b2bca6af741abaf962773589b09c20c0d8cb1963cfe58f3f9645399912336c8f25b23c96cb395b2ce7⟩,
⟨90,9,[w 0,w 1,w 6,w 3,w 5,w 9,w 4,w 2],hints 0x612c4d7cb13612c25abb57612c2584b5d6135997cbae9cac0dabb576134d184bbc9cac0d89b139d4c65abb19612d7d84b5f9d4d7dabb5f612c654bb199d4d7d89b135f2c6545b199d4c6589b19508d7d4135f9d4c658431956511d58c479d511d8444755ec6538319612c79b531e612dddabb57612dddb535a612c79abb1e4b0ddd89b135f2c795bb1e5f2c7989b1e56eddd5bb7755ac795c31e56efe55bbf9558fe55c3f956ec795bb1e490fe58cb199d4c79afb1e9d4c798cb1e56efe5afb619ccc89abb229ccd8e733639ccd8dabb639ccc8a733229ccd8d89b139ccc8a733229ccc8989b229ccd8e733639ccc89823229ccaae732a39cd399823049ccc8a733229cd3998cb199ccc8a23b229ccc898cb229cc8da23c499ccd8d8f31e9ccc89fcb229ccc898f3229ccd8dfcb639cac25abb579cad91b53649cad91abb649cb395b536c9cad919db3b9caf2589b139caf259db159cad9189b159cad9272b649caf2581bc99caf2672bc99cad9181b649caf259f33e9cad918cb199cad919f31b9caf258cb1b9cad91a0b419cb3958f31e9ca74da0b209cad918f3209caf25a1b439cad91913229cad91a1b249caf25913249cb395abb579cad95b53659cad95abb659cb39db536b9cad9596b2d9cb39d89b139cb39596b149cad9589b149cad9581b659cb39e72b059cb39581b039cad9672b659cb39598b319cad958cb199cad9598b1a9cb39d8cb1a9cad959ab359cb39d8f31e9cb3959ab1f9cad958f31f9cb3959bb379cad95913229cad959bb239cb399913239cb395b23649cad95e4b659cad95b23659cb395e4bca⟩,
⟨90,8,[w 0,w 1,w 6,w 3,w 341,w 5,w 4,w 2],hints 0x189bae626ef275bbc778eb9de3135f2c4eb4c346a8d7dd735f6bf0d1afceb75ceb9afb13626be5de3bcad2c4d89b5f778d7f2d4348694c1d73aea070d1abde875cd5eac3136279f1de3bcc36c4d89ccc778ef2f92f9632c0dafb1963cfa98f37775cdddbbbea6eec79d731e6eec4d89b1e778c798f31363cdddde3777f2dd1ba31e6bec798f37463cfe5afb616eeae1bbb1e56ec798f2b863cddd5bb77644f5d9136375cd8db1bd76c6c89d73226c6c4d89b22778c8991313644d8dde363c8cd7dafb22c8cc899135f6455a7232376c6c11b1b22c8cc8991304644d8f233636c6c798f3227f2c899131e644d8dfcb639d6eb9d73647d4d91b23ae6c9915f53eb6c8ced9dbc9626c4de4b3b62ad9189b15792d7dafb646e8d91b235f6c8f25ba3766c9915b2645606c0eb664560cd9181b646c8d05a0e4563cc7ab5b41640d918f320792d0da1b64644c89b2343648f2591324c8af2de5b6575cd95b2bcb6cb91dd73af6cacb596e47626c4f22b2d628d9589b14c8ad7dafb656e8d95b2b5f6cb91dba3756cac0db2e47c8ac1722b03606d9722b656cacd59ae4763cc7b22b3563ed958f31fc8acdd9bb65644c89b2b3764791991323c8ad91b2365792d95b2b646cb915e4bca⟩,
⟨90,9,[w 77,w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x612c2584baa612c25d73ae612c4d7cb13ad2c661a319612d7dd735fad2d7e1a35f612c65d7319ad2d7d89b135f2c657cb19ad2c6589b195f2d7d42b5f612c79f531e612dddd7377612dddf5377612c79d731e5f2ddd89b135f2c797cb1e5f2c7989b1e5f2ddd5bb77494fe58cb19ad2c79afb1ead2c798cb1e56efe5afb61acec89ebb22aced8dd7363aced8debb63acec89d7322aced8d89b13acec8ab3b22acec8989b22aced8eb3b63acf59d8cb19acec8a23b22acec898cb22ace8e223c49aced8d8f31eacec89fcb22acec898f322aced8dfcb63accc25d73aeaccd91f5364accd91d7364acd599f53ebaccd919db3baccf2589b13accf259db15accd9189b15accf259f33eaccd918cb19accd919f31baccf258cb1baccd91a0b41acd5998f31eacc751a0b20accd918f320accf25a1b43accd9191322accd91a1b24accf2591324acd599e5bcbaccd95d7365accd95e5b65acd5a1d73afaccd9596b2dacd5a189b13acd59996b14accd9589b14acd59998b31accd958cb19accd9598b1aacd5a18cb1aaccd959ab35acd5a18f31eacd5999ab1faccd958f31facd5999bb37accd9591322accd959bb23acd59d91323acd599b2364accd95e4b65accd95b2365acd599e4bca6133957cb57accc0dd735761341984bbcaccc0d89b135f2ad1afb5fad2c218cb19ad2c21afb5f5f2be58cb195f2addbbb775f2be58f31e5f2ae1bbb775f2be58f31eacf59db1b63acec1191322acec11b1b63acf59d91322accc0db2364acd599e4bc9acd599b2364accc0de4bc9acd599b2b65accc0eb3303accc0db2b65acd59ab4305⟩,
⟨90,10,[w 0,w 1,w 6,w 3,w 5,w 4,w 2],hints 0x56ac4dd7313612ef1abb57612ef1d735d566c4dabb13610c65abb19612d7dd735f610d7dabb5f530c65d7319610d7d89b13518c65de319610c6589b1950cd7dde35f4c8c79b531e612dddabb57612dddb535a4c6c79abb1e4b2ddd89b134a6c79de31e4a2c7989b1e49edddde377496fe58cb19610c79afb1e610c798cb1e474fe5afb61608c89abb22608d8dd7363608d8dabb63608c89d7322608d8d89b13608c89de322608c8989b22608d8dde363608c118cb19608c8a23b22608c898cb226088e623c49608d8d8f31e608c89fcb22608c898f322608d8dfcb6360675dabb57606d91b5364606d91abb64606c0db536c606d919db3b606f2589b13606f259db15606d9189b15606f259f33e606d918cb19606d919f31b606f258cb1b606d91a0b41606c0d8f31e606755a0b20606d918f320606f25a1b43606d9191322606d91a1b24606f2591324606c0dabb57606d95b5365606d95abb65606c15b536b606d9596b2d606c1589b13606c0d96b14606d9589b14606c0d98b31606d958cb19606d9598b1a606c158cb1a606d959ab35606c158f31e606c0d9ab1f606d958f31f606c0d9bb37606d9591322606d959bb23606c1191323606c0db2364606d95e4b65606d95b2365606c0de4bca⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<352 then
  if i<160 then
   if i<64 then
    if i<32 then
     nb0[(i-0)]?
    else
     nb1[(i-32)]?
   else
    if i<96 then
     nb2[(i-64)]?
    else
     if i<128 then
      nb3[(i-96)]?
     else
      nb4[(i-128)]?
  else
   if i<256 then
    if i<192 then
     nb5[(i-160)]?
    else
     if i<224 then
      nb6[(i-192)]?
     else
      nb7[(i-224)]?
   else
    if i<288 then
     nb8[(i-256)]?
    else
     if i<320 then
      nb9[(i-288)]?
     else
      nb10[(i-320)]?
 else
  if i<512 then
   if i<416 then
    if i<384 then
     nb11[(i-352)]?
    else
     nb12[(i-384)]?
   else
    if i<448 then
     nb13[(i-416)]?
    else
     if i<480 then
      nb14[(i-448)]?
     else
      nb15[(i-480)]?
  else
   if i<608 then
    if i<544 then
     nb16[(i-512)]?
    else
     if i<576 then
      nb17[(i-544)]?
     else
      nb18[(i-576)]?
   else
    if i<640 then
     nb19[(i-608)]?
    else
     if i<672 then
      nb20[(i-640)]?
     else
      nb21[(i-672)]?
def fastViews : Fast.Table View := ⟨91,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨695,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 91 = true := by decide +kernel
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
theorem cn688 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 688 7 = true := by decide +kernel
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
theorem mn43 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 695 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 688 7 mn42 cn688
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 695 = true := mn43
def rootViewIdx : Nat := 90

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
theorem target_norm : norm128 (proj128 target) = 0xffffffccf0800000f000000000000000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xffffffccf0800000f000000000000000#128 : W128) &&
      SignedProjection.vk v == 10 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_10 : ¬ CoreSigned.build SignedProjection.signedOps (0xffffffccf0800000f000000000000000#128 : W128) 10 vars128.toFinset := by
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

end PEqualNP.Outside.V_meta_109679__k11_aux

theorem PEqualNP.Outside.V_meta_109679__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362875505157600956364164895342592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362875505157600956364164895342592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_109679__k11_aux.upper, PEqualNP.Outside.V_meta_109679__k11_aux.lower⟩
