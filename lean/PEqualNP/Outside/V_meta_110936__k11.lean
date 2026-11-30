import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110936__k11_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (340282345450106397323761808798220550144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [16, 15]⟩], 17⟩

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
def wb0 : Array (BitVec 128) := #[0xffff0000ffff0000ffff0000ffff0000,0xcccccccccccccccccccccccccccccccc,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffffffff00000000ffffffff00000000,0x50005000500050005000500050005000,0xffffffffffffffff0000000000000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xcccc000033330000cccc000033330000,0xcc330000cc330000cc330000cc330000,0xcc33cc3300000000cc33cc3300000000,0xcc00cc0033003300cc00cc0033003300,0xcc00cc00cc00cc00cc00cc00cc00cc00,0xcccccccc00000000cccccccc00000000,0x50a050a050a050a00000000000000000,0x50505050505050500000000000000000,0x50a0000050a0000050a0000050a00000,0x50500000505000005050000050500000,0x40404040404040404040404040404040,0x40804080408040804080408040804080,0xcccccccc333333330000000000000000,0xcc33cc33cc33cc330000000000000000,0xf0f0f0f0f0f0f0f00000000000000000,0x50a050a00000000050a050a000000000,0x50505050000000005050505000000000,0xc0c0c0c030303030c0c0c0c030303030,0xc030c030c030c030c030c030c030c030,0xffffffff0000000000000000,0xff000000ff000000000000000000000,0x88228822882288228822882288228822,0x88888888222222228888888822222222,0xaa00aa00aa00aa00000000000000000]
def wb1 : Array (BitVec 128) := #[0xf000f000f000f000000000000000000,0xcc00cc00cc00cc00000000000000000,0xff00ff0000000000000000000000000,0x55005500550055005500550055005500,0x5500550000000000550055000000000,0xa0a00000a0a00000000000000000,0x5050000050500000000000000000,0x5050000000000000505000000000,0x5000000050000000500000005000,0x5500000055000000550000005500000,0x5500550055005500000000000000000,0x4400440044004400440044004400440,0x5000500050005000500050005000500,0xc0c0c0c0303030300000000000000000,0xc030c030c030c0300000000000000000,0x333333330000000000000000,0xff000000ff0000000000,0xc0c0c0c000000000c0c0c0c000000000,0xcc33cc330000000000000000,0xaaaa0000aaaa00000000,0xcccc0000cccc00000000,0xffff0000000000000000,0xc000c0000c000c00c000c0000c000c00,0xa0000000a0000000500000005000,0x8080000080800000404000004040,0x9090000000000000909000000000,0xa5a5000000000000000000000000,0xf0f00000f0f00000f0f00000f0f0,0xa0a0000000000000505000000000,0x9000000090000000900000009000,0x50500000a0a00000000000000000,0x55000000550000000000000]
def wb2 : Array (BitVec 128) := #[0x3c0000003c0000000000,0x50a0000050a00000000000000000,0x4040000040400000404000004040,0xff000000ff000000ff000000ff00,0x8484000084840000000000000000,0x8080000080800000808000008080,0x50000000a000000050000000a000,0xffff0000ffff0000000000000000,0x5500000055000000000000000000,0x50a000000000000050a000000000,0x5555000000000000000000000000,0x9090000090900000000000000000,0xcccc0000cccc0000cccc0000cccc,0x4444000044440000000000000000,0x4080000040800000408000004080,0x4040000080800000404000008080,0xa5000000a5000000000000000000,0xf0f00000f0f000000000,0xc030c03000000000c030c03000000000,0xffff000000000000ffff00000000,0xaaaa0000aaaa0000aaaa0000aaaa,0x50000000000000500000000000,0xc030c0300c030c030000000000000000,0x44004400440044000000000,0x55005500000000000000000,0xffffffffff00ff00ffffffffff00ff00,0x30303030303030300000000000000000,0x400040000000000040004000000000,0x80208020080208028020802008020802,0x80808080020202028080808002020202,0x28280000282800000000,0xc0c0c0c0030303030000000000000000]
def wb3 : Array (BitVec 128) := #[0xffffffffccccccccffffffffcccccccc,0x8080000000000000808000000000,0x5050505000000000,0x50a050a000000000,0x1010000010100000000000000000,0x4040000000000000404000000000,0x30003000300030003000300030003000,0x5a0000005a0000000000000000,0x80808080080808088080808008080808,0x30303030000000003030303000000000,0x48000000480000480000004800,0xcccc000000000000cccc00000000,0xcc33000000000000cc3300000000,0x3c3c0000000000000000,0x5a0000000000005a0000000000,0x2020000020200000000000000000,0xc0c0000003030000c0c0000003030000,0xc03000000c030000c03000000c030000,0xcc000000cc000000cc000000cc00,0xc000c00003000300c000c00003000300,0x8822000088220000882200008822,0xc832c832c832c832c832c832c832c832,0x50000000500000500000005000,0xcc00000033000000cc0000003300,0xc0300000c0300000c0300000c030,0x8888000022220000888800002222,0x30300000303000000000,0xc0c0000030300000c0c000003030,0xc8c8c8c832323232c8c8c8c832323232,0x50005000500050000000000,0x20202020202020202020202020202020,0xfafafafafafafafaaaaaaaaaaaaaaaaa]
def wb4 : Array (BitVec 128) := #[0xc0c0c0c00c0c0c0c0000000000000000,0x50505050505050505050505000000000,0xfffffffff0f0f0f0ffffffff00000000,0xff00ff00ff00ff0000000000000000,0x5000500050005000000000000000000,0x50a050a050a050a050a050a000000000,0x5a000000000000000000000000,0x44004400440044004400440044004400,0x5000000000000000500000000000,0x44004400110011004400440011001100,0x4000000040000000400000004000,0x8080000020200000000000000000,0xcccc000033330000000000000000,0x50000000500000000000000000,0xcc000000cc000000000,0x30300000303000003030000030300000,0xcc33cc33000000000000000000000000,0xcc330000cc330000000000000000,0xf0000000f0000000000,0xcccccccc000000000000000000000000,0xff00ff0000000000ff00ff00000000,0x505000000000000000000000000,0xffffffff000000000000000000000000,0x100010001000100000000000000000,0xf0f00000000000000000,0x500000005000000000000000000,0x500050000000000050005000000000,0xf0f0f0f00000000ffffffff00000000,0xc0c000000c0c0000c0c000000c0c0000,0x200020002000200000000000000000,0x4000400040004000000000000000000,0xffccffccffccffccffccffccffccffcc]
def wb5 : Array (BitVec 128) := #[0xffffffffff00ff000000000000000000,0xcc33cc3388228822cc33cc3388228822,0xa0a00000000000000000,0x90900000000000000000,0xc0c0c0c00000000cccccccc00000000,0xc030c0300000000cc33cc3300000000,0xff00ff0000000000ff00ff00,0xa0000000a00000000000000000,0xff00ff00cc00cc00000000000000000,0xcccccccc22222222cccccccc22222222,0xa000000000a00000000000000000,0x8020000080200000000000000000,0x5500500055005000550050005500500,0x10101010000000001010101000000000,0xcc33cc33cc00cc00cc33cc33cc00cc00,0x4000400000000000004000400000000,0x14000000140000001400000014000000,0xff00ff0000000000ff00ff0000000000,0x50505050404040405050505040404040,0x400040000400040000000000000000,0xf000f000f000f00000000000000000,0x330033000000000033003300000000,0x3c0000003c000000000000000000,0x50500000000000000000,0x100010000100010000000000000000,0x3c000000000000003c0000000000,0x4400440000000000440044000000000,0x4400000044000000440000004400000,0x8000000008000000800000000800,0x4400440044004400000000000000000,0x10001000000000001000100000000000,0x14001400000000001400140000000000]
def wb6 : Array (BitVec 128) := #[0x14001400140014000000000000000000,0x1200000012000000120000001200,0x1212000000000000121200000000,0x1212000012120000000000000000,0xa5000000a50000000000,0xff00000000000000000,0xcc00cc0000000000cc00cc00000000,0xff00ff0000000000ffffffff00000000,0xaa000000aa000000000,0x1010000000000000404000000000,0x2800000028000000280000002800,0xcccccccc33003300cccccccc33003300,0x1000000010000000400000004000,0x4000000010000000400000001000,0x4010000000000000401000000000,0x84840000848400000000,0x500050005000500000000000000000,0x4010000040100000000000000000,0x5000000000500000000000000000,0x100010000000000010001000000000,0x4040000010100000000000000000,0x50a050a05000500050a050a050005000,0xa000a00000000000a000a000000000,0x50505050500050005050505050005000,0xa0a00000a0a000000000,0x50000000500000000000,0x10201020000000001020102000000000,0x50a050a04080408050a050a040804080,0xffffffff00ff00ffffffffff00000000,0x50a00000000000000000,0xff00000000000000ff0000000000,0xff00ff0000000000000000]
def wb7 : Array (BitVec 128) := #[0x8080000000000000404000000000,0xcc33cc3344004400cc33cc3344004400,0x8484000000000000000000000000,0x4400000044000000000000000000,0x500000005000,0xa000000000000000500000000000,0xff00000000000000ff00,0x1020000010200000000000000000,0x4000000080000000400000008000,0x330033003300330000000000000000,0x1010000020200000000000000000,0x8400000084000000000000000000,0x50a050a00000000000000000,0x9000000000000000900000000000,0x8000000080000000400000004000,0x5500000000000000000000000000,0xffffffffcccccccc0000000000000000,0xcccccccc11001100cccccccc11001100,0x44444444111111110000000000000000,0x50205020500050005020502050005000,0x4444000000000000000000000000,0x8000000080000000800000008000,0x40a040a04080408040a040a040804080,0x90000000900000000000000000,0x505050500000000000000000,0x5500000055000000550000005500,0x44114411441144110000000000000000,0xa500000000000000000000000000,0xfcfcfcfcfcfcfcfccccccccccccccccc,0xaaffaaffaaffaaffaaaaaaaaaaaaaaaa,0xffff0000cccc0000ffff0000cccc,0x4080000000000000408000000000]
def wb8 : Array (BitVec 128) := #[0x50105010500050005010501050005000,0xff00ff00ffffffff0000000000000000,0x40504050404040404050405040404040,0xc832c832c832c8328822882288228822,0x50000000a00000000000000000,0xc8c8c8c8323232328888888822222222,0x505000000000,0x33333333303030303333333300000000,0xcc00cc003300330000000000000000,0x10001000100010001000100010001000,0x55005500005500550000000000000000,0x441144110000000000000000,0x100000001000000040000000400000,0x8400000000840000000000000000,0x5500440055004400550044005500440,0x55000000005500005500000000550000,0x500050005000500050005000000000,0x1400000014000000000000000000,0xff00ffffffffff0000000000000000,0xffffffff00ff00ff0000000000000000,0x40400000404000000000,0x4000400040004000400040004000400,0x111111110000000000000000,0x3000000030000000300000003000,0x80800000808000000000,0xc8c8c8c8323232320000000000000000,0x880000002200000000000000000,0x200020000000000080008000000000,0x4411000000000000000000000000,0xff00ff00ff00ff000000000000000000,0x4400000011000000000000000000,0x44004400004400444400440000440044]
def wb9 : Array (BitVec 128) := #[0x50505050505050504040404040404040,0x400000002000000040000000200000,0x48000000000000480000000000,0x8080000008080000000000000000,0x1000000020000000400000008000,0x8000000002000000800000000200,0x80000000800000800000008000,0x30003000f000f000000000000000000,0xc0000000c000000000000000000,0xffffffff30303030ffffffff00000000,0x4400000000440000000000000000,0x400040040004000000000000000000,0x55005500000000005500550000000000,0x5000000000a00000000000000000,0xff00ff000000000000000000,0xa5a50000000000000000,0xc0c0c0c333333330000000000000000,0x8421000000000000000000000000,0x44444444000000004444444400000000,0x5000500050005005500550055005500,0x40404040101010104040404010101010,0x400000001000000040000000100000,0x100000001000000010000000100000,0x200020000000000020002000000000,0xff00cc00ff000000000000000000000,0x8010000080100000000000000000,0x4040000008080000000000000000,0x800080000000000080008000000000,0x10201020102010201020102000000000,0x820000000000000082000000000,0x4040000020200000000000000000,0x404000040400000000000000000]
def wb10 : Array (BitVec 128) := #[0x2020000000000000202000000000,0x4000000040000000004000000040000,0x4000000000400000400000000040,0x2424000000000000000000000000,0x10001000002000200000000000000000,0x1010000010100000101000001010,0x2400000024000000000000000000,0x44114411000000004411441100000000,0x800000002000000080000000200,0x44440000111100004444000011110000,0x880000000000000088000000000,0x2000000020000000400000004000,0x8000000010000000800000001000,0x2020000000000000404000000000,0x99000000000000000000,0x1010000000000000808000000000,0x88880000000000000000,0x400040001000100000000000000000,0x800000002000000080000000200000,0x400000040000000040000004000000,0x100000000100000020000000020000,0xc00000000000000030000000000,0x50a050a050a050a04080408040804080,0xa0000000000000500000000000,0x50505050500050005000500050005000,0x8020000000000000802000000000,0xffffffff33333333ffffffff00000000,0x100000001000001000000010000000,0x400000000400000080000000080000,0x40004000040004000000000000000000,0x40000000400000400000004000,0x40000000800000400000008000]
def wb11 : Array (BitVec 128) := #[0x3c3c0000282800000000,0x400040000100010000000000000000,0x4000000040000000001000000010000,0x50005000005000505000500000500050,0x40800000408000000000,0x40004000000000000040004000000000,0x5000000a0000000000000000000,0x200000002000001000000010000000,0x200020000000001000100000000000,0x50a050a0408040804080408040804080,0x2000000002000000200000000200,0x3000000000000000300000000000,0x9000000000900000000000000000,0x800000008000000080000000800,0x8020000008020000000000000000,0xcccccccc222222220000000000000000,0x400040000000000080008000000000,0x3000000003000000000000000000,0x8080000002020000000000000000,0x200000002000000080000000800000,0x4000000008000000400000000800,0x88cc88cc223322330000000000000000,0x40000000400000040000000400,0x50000000000000050000000000,0x8000000000800000400000000040,0x1414000000000000000000000000,0x100010000000000020002000000000,0x100010000000001000100000000000,0x800080002000200000000000000000,0x404000080800000000000000000,0x550000000000000000000000000,0xf5f0f5f0f5f0f5f05500550055005500]
def wb12 : Array (BitVec 128) := #[0x10100000101000000000,0xa0000000500000000000,0x90000000900000000000,0x8000000020000000400000001000,0x100010000000000040004000000000,0x4000000020000000400000002000,0x40000000040000000040000000040000,0x8400000021000000000000000000,0x80800000404000000000,0xffffffff00f000f0ffffffff00000000,0xf000f000000000000000000,0xcc00cc00fc00fc00000000000000000,0x800000008000000020000000200,0xff00ff00f000f000000000000000000,0x3000300030003000000000000000000,0xff00ff0030003000000000000000000,0x440000004400000000000000000,0x44110000441100004411000044110000,0x4000000010000000004000000010000,0x1000000010000000800000008000,0x4000400010001000000000000000000,0x8010000000000000801000000000,0xcc00cc0000000000000000000000000,0x8080000010100000000000000000,0xcc0000cccc00000000,0xa000a000a000a00000000000000000,0x400000000400000040000000040000,0x55555555550055005555555555005500,0xc0c0c0c000000000,0x480000004800000000000000000,0xc0c0c0c0000000000000000000000000,0xff000000000000000000]
def wb13 : Array (BitVec 128) := #[0x4000400000000000001000100000000,0xcc00000000000000cc0000000000,0xc030c03cc33cc330000000000000000,0x1020000000000000408000000000,0x55000000550000000000,0x440044000000000,0x10000000001000001000000000100000,0x10001000001000100000000000000000,0x4000000040000000100000001000000,0xfc00fc00fc00fc00000000000000000,0x55005000000000005500500,0x5500500000000000550050000000000,0x33333333333333330000000000000000,0x10101010101010101010101000000000,0x1000000010000000100000001000,0xf000f000f000f00ff00ff00ff00ff00,0x50505050404040404040404040404040,0x40004000400040000000000,0x550000000000000055000000000,0x44004400000000000000000,0x4000400040004000000000,0x4000000000800000400000000080,0x5000000050000000000,0x38380000383800000000,0x50505050505050505000500050005000,0x10101010101010100000000000000000,0x8020000000000000401000000000,0x4020000000000000402000000000,0xee00ee00aa00aa00000000000000000,0xa000a000a000a000a000a000000000,0x50a050a0500050005000500050005000,0x8000000000800000800000000080]
def wb14 : Array (BitVec 128) := #[0x90000000000000900000000000,0x404000004040000000000000000,0x200000002000000020000000200000,0x4020000040200000000000000000,0x400040002000200000000000000000,0x50a050a050a050a05000500050005000,0x14140000000000000000,0x10201020102010200000000000000000,0xcccc0000000000000000,0x404000004040,0x5500550055000000550055005500000,0xcccccccc30303030cccccccc00000000,0x100000000100000010000000010000,0x400000000100000040000000010000,0x10000000002000001000000000200000,0x40104010401040104010401040104010,0x80000000800000400000004000,0xcc33cc33882288220000000000000000,0x2000000020000000200000002000,0x88338833883388330000000000000000,0xcc33cc33c030c030cc33cc3300000000,0x4010000080200000000000000000,0x4000400000000000100010000000000,0x500000050000000000000000000,0x8000000020000000800000002000,0x820000008200000000000000000,0xc832c832c832c8320000000000000000,0x5a0000000000000000000000000,0x4080000010200000000000000000,0x5000500000000000550055000000000,0xcc33cc33440044000000000000000000,0xa4a00000a0800000000000000000]
def wb15 : Array (BitVec 128) := #[0xa5a50000a5a50000000000000000,0x102010200000000000000000,0x50a050a0408040800000000000000000,0x5a0000005a00005a0000005a00,0x4000400010000000004000000000000,0x50a050a050a0408050a0000050a00000,0xccc0ccc033303330cc00cc0033003300,0x500050005000500040004000400040,0x8080000020000000800000000000,0xcc33cc33cc00cc000000000000000000,0x50500000a0800000400000000000,0x4400440044000400440040000000000,0x50500000a0a0000050500000a0a0,0x5500550005000500550055000000000,0x5000000000500000500000000050,0x4000400040004000001000100010001,0x5000500055005500000000000000000,0x5500550050005000550055005000500,0x500000005000000050000000500,0xcf00cf00cc00cc00000000000000000,0xfffff0f0ffff0000ffff0000ffff0000,0x50a0000050800000400000000000,0xfafa0000aaaa00000000,0x50505050505050005050000050500000,0x1414000014140000000000000000,0x50a050a0000000005000500000000000,0x50a050a050a050a000a000a000000000,0x50a050a0500050000000000000000000,0x5050000a0a00000000000000000,0xcc33cc33c832c832cc33cc3300000000,0xc832c83200000000c832c832,0xc0c0c0c030303030000000000000000]
def wb16 : Array (BitVec 128) := #[0x50a0000050a0000050a0000050a0,0x50a050a01020102050a050a000000000,0x4010000040000000400000000000,0xc030c0304000400cc33cc3344004400,0x9090000090900000909000009090,0x50a050a0000000004080408000000000,0x440000004400000044000000440,0xc0c0c0c00c0c0000c0c000000c0c0000,0x4080000010000000400000000000,0x5040000050400000504000005040,0xcc33cc33cc33cc33cc33cc33cc33cc33,0xa0a00000a0800000400000000000,0xa0a00000a0a00000505000005050,0x4080408050a050a00000000000000000,0x50a050a050a050a01020102000000000,0xcc00000000000000cc00000000,0xaaffaaffaaffaaff0000000000000000,0x500000004000004a0000000000,0x100010000100010020002000020002,0x50005000505050500000000000000000,0x4000400040000000001000000000000,0xf0f0f0f00000000000000000,0x50505050000000005000500000000000,0x50005000000000005050505000000000,0x8080000002000000800000000000,0x50505050005000505050505000000000,0x8484000021210000000000000000,0x5050000000500000505000000000,0xffffffffaaffaaffffffffff00000000,0x10101010101010101000100010001000,0xcc33cc30cc33c800cc33cc0000000000,0x10001000002000001000000000000000]
def wb17 : Array (BitVec 128) := #[0xfff0fff0f0f0f0f0ff00ff0000000000,0x10001000002000201000100000200020,0x40404040000000005050505000000000,0x50505050505050500050005000000000,0x200020002000001000000000000000,0xcc000000000,0xfffffef0fffffac0ffffee0000000000,0x500050005000500050a050a050005000,0x5000500000000000000000,0x3000000003000000300000000300,0x200020002000200080008000800080,0x5050505050005000,0x50505050500050000000000000000000,0xf0f0f0f0fff0fff000000000ff00ff00,0xc030c03040004000c030c03040004000,0xcccc000033000000000000000000,0x50005000505050505000500050005000,0x10001000101010101000100010001000,0xffcc0000000000000000,0x505050500000000040404040,0x5050000050500000505000005050,0x40404040505050504040404040404040,0xc0c0c0c00c0c0c0cc0c0c0c000000000,0xcc00cc00000000000000000,0xa000a000a000a00080008000800080,0x5050000010100000505000000000,0x50005000500050005050505050005000,0x5555000055550000000000000000,0xcc30cc30cc30cc30cc00cc00cc00cc00,0x100010001000000040000000000000,0x50a050a040804080,0x100010001000100040004000400040]
def wb18 : Array (BitVec 128) := #[0x400040040000000040000000000000,0x50505050000000000000000000000000,0x50505050101010105050505000000000,0xff00ff00000000ffffffff00000000,0xcc33cc33440044004400440044004400,0x200020002000000080000000000000,0xff000f00ff000000000000000000000,0xffffffffff00ff00ff00ff00ff00ff00,0xc0c0c0c01000100cccccccc11001100,0xc000c000c000c000000000000000000,0xff00cc00ff000c00000000000000000,0xffff0000ff000000ffff0000ff00,0xf000f00000000000000000000000000,0x323232320000000032323232,0x44444444111111114444444411111111,0xccc0000032000000cc0000000000,0xcccc000033330000cccc00003333,0x3300330000000000000000000000000,0xc0c0c0c010001000c0c0c0c010001000,0xcccccccc222222228888888822222222,0xcf00cf0000000000000000000000000,0xff00cf00ff000000000000000000000,0xff00ff000c000c00000000000000000,0xff000c00ff000c00000000000000000,0xc000c000cc00cc00000000000000000,0x9090000090000000909000009000,0xc4c0c4c0313031304400440011001100,0xffff0000ffff00000000,0xf0c00000f0c000000000,0x4440000010000000000000000000,0x50a050a050a050a050a050a050a050a0,0xfac00000ee0000000000]
def wb19 : Array (BitVec 128) := #[0x8080000010100000808000001010,0x820000008200000082000000820,0x50000000a0000050000000a000,0xac000000e0000000000,0xc0c0c0c03000300cccccccc33003300,0x50505050505050505050505050505050,0x5a000000000000400000000000,0xc030c0300c030c03c030c03000000000,0xc030c03000000000,0xc030c030000000000000000000000000,0x30303030303030303030303030303030,0xc030c0300c030000c03000000c030000,0xa0800000400000000000,0x44444440111110004444440000000000,0x408040800000000050a050a000000000,0xc0c0000003030000c0c000000000,0xfcfcfcfc00000000cccccccc,0xc0c0c0c003030303c0c0c0c000000000,0xffcc0000cccc00000000,0x50a050a050a0508050a0400000000000,0x30303030000000000000000,0x3030303000000000,0xff00ff00ff00ff00000000000000000,0xff00000000000000ff00000000,0x5000000000400000400000000000,0xcc000000cc00000000,0xffffffffffffffffffffffffffffffff,0xff00ef00ff00ac00000000000000000,0xf000f0000000000000000000000000,0x50000000a000,0x5000500050a050a00000000000000000,0xfc00fc00f000f000000000000000000]
def wb20 : Array (BitVec 128) := #[0xff33ff33ff33ff33ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff,0xffcc0000ffcc0000ffcc0000ffcc,0x5a0000005a00000000000000000,0x909000000000,0x330000cc330000000000000000,0xc000c000c000c00000000000000000,0x4080408050a050a04080408040804080,0x80008000a000a00080008000800080,0xcc00cc00cc33cc330000000000000000,0x50000000800000400000000000,0xcccccccc00330033cccccccc00000000,0x408040804080408050a050a040804080,0x50a0000050a0000050a000000000,0x44114411441144114411441144114411,0x14001400140010001400040000000000,0xcc00cc0000000000cccccccc00000000,0x14001400140014001400140014001400,0x1212000012120000121200001212,0xcc33cc33cc00cc00cc00cc00cc00cc00,0xcc300000c8000000cc0000000000,0x500050000000000050a050a000000000,0xcccccccc33003300cc00cc0033003300,0xc0c0c0c003030200c0c0c00000000000,0xc0c000000c0c0000c0c000000000,0x50a050a000a000a050a050a000000000,0x50a0000000a0000050a000000000,0x50a050a00000000050005000,0xcc00cc0033333333cc00cc0033003300,0xffffffff55005500ffffffff55005500,0x50505050000000004040404000000000,0x10201020102010201000100010001000]
def wb21 : Array (BitVec 128) := #[0x4000400010001000004000400010001,0x30303030303030303030303000000000,0xc0c0c0c003000300c000c00003000300,0xc0c0c0c030003000c0c0c0c030003000,0xa0800000a40000000000,0x2020000020000000400000000000,0xa000000000000100000000000,0xc0c0c0c00c0c0c0cc0c0c0c00c0c0c0c,0x30303030000000000000000000000000,0xfef00000fac00000ee0000000000,0xa5840000a5840000000000000000,0x30303030303000003030000030300000,0x380000002c0000000000,0xf0f0f0f0000000000000000000000000,0xff0000000000000000,0x3c000000380000002c0000000000,0xcc00cc00333333330000000000000000,0xc0c0c0c00c0c0800c0c0c00000000000,0x5050000080800000505000008080,0xcccc000033000000cccc00003300,0xc00000008000000020000000000,0x55005500550000000000000,0x50a050a050005000,0xcc000033330000000000000000,0xcc330000cc000000cc330000cc00,0x50a000001020000050a000000000,0x1210000012000000020000000000,0xcc330000cc000000000000000000,0xc030c0300c030800c030c00000000000,0x8080000002020000808000000202,0x4411000044110000000000000000,0x40000000000000400000000000]
def wb22 : Array (BitVec 128) := #[0x50500000505000000000,0x40004000040004000040004000040004,0xc030c030c030c030000000000000000,0xff00ff00cc00cc00ff00ff00cc00cc,0x200020002000200020002000200020,0x99990000000000000000,0x5000000000800000400000000000,0x450000000400000000000000000,0x4010000040100000401000004010,0x303030300000000000000000,0x800080002000000080000000000000,0xcc00000000000000cc00,0x5400000000400000000000000000,0x8480000020000000000000000000,0xcc00cc00cc33cc33cc00cc00cc00cc00,0xc030c030c000c00cc33cc33cc00cc00,0x90000000800000800000000000,0x4a0000000800000000000000000,0x8420000080000000000000000000,0x400040000400000040000000000000,0xffcc0000ffcc00000000,0x2020000020200000202000002020,0x4040000020000000400000000000,0x550000005000000055000000500,0x300030000300030030003000000000,0x10001000001000101000100000100010,0x1010000010100000404000004040,0x5500550055005500550055005500550,0x50400000400000000000,0x400040000400040080008000080008,0x3030000030300000303000000000,0x4400400044004000440040004400400]
def wb23 : Array (BitVec 128) := #[0x8020000008020000802000000802,0x480000000000,0x3c3c00003c3c00000000,0x4000400040004000004000400040004,0xc030c0300c000c00c000c0000c000c00,0xffffffff550055000000000000000000,0x3000000002000000200000000000,0xffffffffff00ff00ffffffff00000000,0x40404040404040405050505040404040,0x98800000000000000000,0x408000004080,0x1020000010200000408000004080,0x50505050505050405050400000000000,0xc430c430c430c4304400440044004400,0xc030c0308020802cc33cc3388228822,0x50a050a00000000040804080,0xa500000000a50000000000000000,0xcccccccc22332233cccccccc00000000,0xccccccc033333200cccccc0000000000,0x50000000500000100000001000,0xa400000000800000000000000000,0x33330000000000000000,0x505050500000000050005000,0x8020000080000000400000000000,0x1010000010000000400000000000,0x5a0000005a0000480000004800,0x4040000010000000400000000000,0x5080000050800000508000005080,0x55005000550050000000000,0x33000000000000003300000000,0x8010000080000000800000000000,0x100010001000000010000000000000]
def wb24 : Array (BitVec 128) := #[0x5500550000000000000000000000000,0x5050000050400000400000000000,0xc0000000c000000030000000300,0x1020000010000000400000000000,0x400000050400000000000000000,0x820000008000000080000000000,0x400040040004000040004004000400,0xa5a50000a5a500000000,0x800080002000200080008000200020,0xcccccccc010101010000000000000000,0xc030c030c000c000c030c030c000c000,0x4020000040000000400000000000,0xcc33cc3300330033cc33cc3300000000,0xa0000000a00000500000005000,0x4040000008080000404000000808,0x50a0000050a000000000,0x50a050a050a0000050a0000050a00000,0x5500000000550000000000000000,0x4000400040000000004000000000000,0x8080000020200000808000002020,0x10000000000000100000000000,0x5050000050500000505000000000,0x8020000080200000401000004010,0x8080000020000000400000000000,0x5500450055000400550040000000000,0x5500550050005000000000000000000,0x4010000080200000401000008020,0x5000000000a000005000000000a0,0x4010000080000000400000000000,0xcc00cc000c000c00000000000000000,0xff000000ff000000000,0x4444000011110000000000000000]
def wb25 : Array (BitVec 128) := #[0xc0c0c0c003030303c0c0c0c003030303,0x900000009000,0x550000005500000000000000000,0x3c0000000000,0x40404040505050500000000000000000,0xa0a00000505000000000,0x400040001000100040004000100010,0x55005500005500555500550000550055,0xcc000000cc0000000000,0x10001000102010201000100010001000,0xc0c0c0c02020202cccccccc22222222,0x400040002000000040000000000000,0x50a050a0000000000000000000000000,0x4020000040200000402000004020,0x8010000080100000801000008010,0x44114410441140004411440000000000,0x4410000040000000000000000000,0x50800000400000000000,0xcc00cc0000000000cc33cc3300000000,0x90000000900000900000009000,0x100010000100010010001000010001,0x8080000010000000800000000000,0x1010000000000000101000000000,0xcc33cc33040104010000000000000000,0x90800000800000000000,0x9080000090800000908000009080,0xff00ff00ffffffffff00ff00ff00ff00,0x50000000500000050000000500,0x50000000400000040000000000,0x4040000008000000400000000000,0x14001000140010001400100014001000,0x400000004000000040000000400]
def wb26 : Array (BitVec 128) := #[0xcccccccc110011000000000000000000,0xcccccccc330033000000000000000000,0x2420000020000000000000000000,0x33000000000000003300,0x3800000038000000380000003800,0x2424000024240000000000000000,0x10001000001000001000000000000000,0xc030c0300c030c03c030c0300c030c03,0xffcc000000000000ffcc,0xc0c0c0c003030000c0c0000003030000,0x1410000010000000000000000000,0x5450000050400000000000000000,0x9090000080800000909000008080,0x9090000090800000800000000000,0x505000050500000000000000000,0xa0a00000a0000000505000005000,0x200020002000000020000000000000,0xa0a0000080800000505000004040,0xa0800000a0800000504000005040,0xa5a50000a5000000000000000000,0xa5a5000084840000000000000000,0x1010000010100000808000008080,0x8080000008080000808000000808,0xc03000000c030000c03000000000,0x400040002000200040004000200020,0x12000000120000000000000000,0xcc33cc33882288228822882288228822,0x8080000008000000800000000000,0x400040000100010040004000010001,0x30303030303030003030200000000000,0x50505050505050501010101000000000,0x101010100000000000000000]
def wb27 : Array (BitVec 128) := #[0x50505050404040400000000000000000,0x90900000909000000000,0x50505050505040405050000050500000,0x202000000000000020200000000,0xcc00000000000000000,0x848400000000,0xcc330000cc330000cc330000cc33,0x84840000000000000000,0x4000000a0800000000000000000,0xa0000000a0000000000,0x400040000100000040000000000000,0x100010001000101000100010001000,0x3c000000000000000000,0x5500050055000000550005005500000,0x30000000300000000000,0x14000000140000000000,0x28000000280000000000,0x3c0000003c0000003c0000003c00,0x5500550000000000ffffffff00000000,0x55005400005500405500440000000000,0x5500000000000000000,0x1010000020000000400000000000,0x4400000044000000000,0x1010000020200000404000008080,0x55004400550044000000000,0x33000000330000000000,0xc0000000c0000000000,0xa000000000a00000500000000050,0x120000000000005a0000000000,0x100010001000001000000000000000,0x5555000055000000000000000000,0xf300f30000000000000000000000000]
def wb28 : Array (BitVec 128) := #[0x5555000044440000000000000000,0x50400000a080000050400000a080,0x5544000055440000000000000000,0x50000000000000100000000000,0x5a000000000000480000000000,0x1010000010000000800000000000,0x880000002200000088000000220,0x100010001000100010001000100010,0x5000500050a050a05000500050005000,0xc0c0c0c0000000000000000,0x55000400550040000000000,0x50a000000000,0x2020000020200000404000004040,0x808000008080,0x4040000020200000404000002020,0x880000002000000080000000000,0x5000400055004400500040005500440,0xcccccccc32323232cccccccc00000000,0xcccccccc110011004400440011001100,0x9000000000800000800000000000,0x4000400040004000100010001000100,0x50505050505000005050000050500000,0x2020000020000000200000000000,0x9000000000900000900000000090,0x8421000084210000000000000000,0x400040001000000040000000000000,0x8020000008000000800000000000,0xa000a00000000000000000,0x8080000020200000404000001010,0x5050000050000000505000005000,0xc030c030000000000000000,0x480000004800]
def wb29 : Array (BitVec 128) := #[0xcccccccc33333333cccccccc33333333,0x50000000400000400000000000,0x50a050a050a0500050a0000050a00000,0x48000000480000000000000000,0x50500000a000000050500000a000,0x200020002000201000100010001000,0x400040000400000080000000000000,0x404000008080,0x50a000005000000050a000005000,0x50a000004080000050a000004080,0xaaffaaff00000000aaffaaff00000000,0x55005500ffffffff0000000000000000,0xa000000000800000400000000000,0x40004000040000000040000000000000,0x400040000400040040004000040004,0xc000c00003000300c000c000000000,0x55005500550055000000000,0x100010000100000020000000000000,0xcc33cc3388338833cc33cc3300000000,0x5050505040404040,0xfff0fff0ff00ff00ff00ff00ff00ff00,0x5050000040400000505000004040,0x4080000010200000408000001020,0xa0000000800000400000000000,0x4000400040000000100000000000000,0x100010000100000010000000000000,0x4040000010100000404000001010,0x400040005000500040004000400040]
def wordsGet (i : Nat) : Option (BitVec 128) :=
 if i<480 then
  if i<224 then
   if i<96 then
    if i<32 then
     wb0[(i-0)]?
    else
     if i<64 then
      wb1[(i-32)]?
     else
      wb2[(i-64)]?
   else
    if i<160 then
     if i<128 then
      wb3[(i-96)]?
     else
      wb4[(i-128)]?
    else
     if i<192 then
      wb5[(i-160)]?
     else
      wb6[(i-192)]?
  else
   if i<352 then
    if i<288 then
     if i<256 then
      wb7[(i-224)]?
     else
      wb8[(i-256)]?
    else
     if i<320 then
      wb9[(i-288)]?
     else
      wb10[(i-320)]?
   else
    if i<416 then
     if i<384 then
      wb11[(i-352)]?
     else
      wb12[(i-384)]?
    else
     if i<448 then
      wb13[(i-416)]?
     else
      wb14[(i-448)]?
 else
  if i<704 then
   if i<576 then
    if i<512 then
     wb15[(i-480)]?
    else
     if i<544 then
      wb16[(i-512)]?
     else
      wb17[(i-544)]?
   else
    if i<640 then
     if i<608 then
      wb18[(i-576)]?
     else
      wb19[(i-608)]?
    else
     if i<672 then
      wb20[(i-640)]?
     else
      wb21[(i-672)]?
  else
   if i<832 then
    if i<768 then
     if i<736 then
      wb22[(i-704)]?
     else
      wb23[(i-736)]?
    else
     if i<800 then
      wb24[(i-768)]?
     else
      wb25[(i-800)]?
   else
    if i<896 then
     if i<864 then
      wb26[(i-832)]?
     else
      wb27[(i-864)]?
    else
     if i<928 then
      wb28[(i-896)]?
     else
      wb29[(i-928)]?
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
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
def lb25 : Array Nat := #[3197,3201,3205,3209,3213,3217,3221,3225,3229,3233,3237,3241,4098,4102,4106,4110,4114,4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,4174]
def lb26 : Array Nat := #[4178,4182,4186,4190,4194,4198,4202,4206,4210,4214,4218,4222,4226,4230,4234,4238,4242,4246,4250,4254,4258,4262,4266,4270,4274,4278,4282,4286,4290,4294,4298,4302]
def lb27 : Array Nat := #[4306,4310,4314,4318,4322,4326,4330,4334,4338,4342,4346,4350,4354,4358,4362,4366,4370,4374,4378,4382,4386,4390,4394,4398,4402,4406,4410,4414,4426,4430,4434,4438]
def lb28 : Array Nat := #[4442,4446,4450,4454,4458,4466,4470,4474,4478,4482,4486,4490,4494,4498,4502,4506,4510,4514,4518,4522,20996,21012,21024,21028,21036,21040,21044,21048,21052,21092,21100,21108]
def lb29 : Array Nat := #[21116,21124,21132,21136,21140,21148,21152,21168,21248,21252,21264,21268,21280,21380,21512,21528,21536,21540,21544,21548,21552,21556,21560,21564,21576,21592,21600,21604,21608,21612,21616,21620]
def lb30 : Array Nat := #[21624,21628,21632,21636,21640,21644,21648,21652,21656,21660,21664,21668,21680,21768,21776,21792,21800,21888,21896,22052,22060,22068,22076,22148,22156,22164,22172,22180,22184,22192,22280,22284]
def lb31 : Array Nat := #[22304,22312,22404,22696,22700,22712,22928,23076,23092,23156,23188,23196,23200,23204,23212,23216,23296,23300,23304,23308,23316,23328,23336,23576,23580,23584,23588,23592,23596,23600,23604,23608]
def lb32 : Array Nat := #[23612,23648,23652,23656,23660,23672,23696,23700,23704,23708,23728,23732,23816,23840,23848,23940,24092,24100,24108,24112,24116,24124,24208,24212,24220,24240,24244,24248,24352,24360,24640,24644]
def lb33 : Array Nat := #[24648,24656,24660,24664,24672,24676,24680,24684,24688,24692,24696,24700,24704,24708,24712,24716,24720,24724,24728,24732,24736,24752,24756,24764,24960,25156,25172,25188,25220,25236,25664,25668]
def lb34 : Array Nat := #[25672,25676,25680,25684,25688,25692,25696,25700,25704,25708,25712,25716,25720,25724,25736,25740,25752,25756,25796,25992,26252,26268,26688,26692,26704,26708,26712,26720,26728,26736,26744,26768]
def lb35 : Array Nat := #[26772,26776,26784,26800,26828,26896,27204,27220,27228,27248,27256,27284,27292,27312,27340,27344,27712,27716,27720,27724,27728,27732,27736,27744,27752,27768,27800,27804,27860,27920,28236,28244]
def lb36 : Array Nat := #[28252,28280,28316,28372,28376,28736,28744,28768,28776,28784,28816,28832,28848,28892,28944,28960,29792,29800,29808,29816,29872,29924,29992,30800,30804,30832,30840,30896,30956,31988,35856,35860]
def lb37 : Array Nat := #[35864,35868,35880,35888,35896,35900,35920,35928,35932,35944,35960,35984,35992,35996,36096,36104,36108,36112,36116,36128,36136,36224,36232,36376,36380,36408,36412,36436,36444,36472,36500,36504]
def lb38 : Array Nat := #[36508,36616,36620,36624,36628,36632,36640,36648,36736,36744,36748,37380,37396,37408,37412,37420,37424,37428,37436,37476,37492,37500,37508,37552,37628,37636,37644,37648,37652,37660,37664,37672]
def lb39 : Array Nat := #[37760,37764,37772,37792,38404,38436,38444,38448,38452,38460,38508,38524,38660,38668,38676,38688,38692,38696,38788,38960,38964,38968,38972,39024,39028,39056,39060,39088,39168,39184,39188,39200]
def lb40 : Array Nat := #[39204,39208,39212,39296,39328,39472,39476,39480,39484,39600,39700,39712,39720,39728,39808,39840,39992,39996,40056,40060,40208,40212,40232,40244,40504,40508,40720,40724,40744,40760,41024,41028]
def lb41 : Array Nat := #[41040,41044,41048,41056,41064,41072,41080,41216,41220,41224,41232,41236,41248,41256,41268,41276,41540,41732,41748,41788,42056,42060,42248,42252,42280,42308,42820,43088,43092,43096,43104,43120]
def lb42 : Array Nat := #[43280,43284,43296,43304,43340,43604,43612,43632,43796,43856,44120,44136,44328,44636,45120,45136,45152,45156,45160,45168,45172,45344,45352,45404,45472,46144,46152,46176,46184,46188,46200,46204]
def lb43 : Array Nat := #[46376,46436,46496,47216,49836,49848,50048,50064,50860,50872,51088,51096,51216,51220,51344,51348,51352,51356,51360,51376,51456,51460,51472,51476,51488,51496,51584,51588,51592,51596,51616,51856]
def lb44 : Array Nat := #[51860,51864,51868,51888,51972,51988,52000,52096,52100,52104,52112,52128,52240,52244,52248,52368,52376,52380,52480,52484,52488,52492,52496,52500,52520,52616,52620,52628,52640,52884,52888,52892]
def lb45 : Array Nat := #[52996,53004,53008,53012,53128,53132,53144,53796,53892,54020,54036,54148,54176,54400,54408,54432,54528,54536,54560,54568,54656,54660,54664,54668,54688,54692,55172,55180,55440,55444,55472,55568]
def lb46 : Array Nat := #[55572,55584,55712,55984,56084,56224,56472,56616,57728,57732,58760,58764,59472,61856,4325678,4325682,4325750,4325754,4325770,4329774,4329778,4329782,4391214,4391218,4391294,4391298,4395310,4395314,4395370,4395382,4395386,4395398]
def lb47 : Array Nat := #[4395426,4399402,4399406,4399410,4399478,4399482,4456810,4456822,4456826,4456830,4456834,4460906,4460914,4460918,4460922,4460934,4460946,4460962,4465014,4465018,4465042,4465062,4465066,4469098,4469106,4469110,4469114,4469118,4469122,4469126,4469134,4469138]
def lb48 : Array Nat := #[4469142,4469146,4469150,4469154,4526498,4526502,4526506,4530594,4530598,4530602,4534690,4538786,4538790,4538794,5308714,5308718,5308750,5308778,5308790,5308794,5374250,5374254,5374258,5378346,5378350,5378354,5439786,5439790,5439794,5439850,5439858,5439862]
def lb49 : Array Nat := #[5439866,5443882,5443886,5443890,5443946,5443966,5443970,5443974,5444002,5447978,5447982,5447986,5448054,5448058,5505386,5505414,5509482,5509486,5509490,5509510,5509538,5513590,5513594,5513610,5513638,5513642,5517674,5517686,5517690,5517702,5517710,5517730]
def lb50 : Array Nat := #[5575074,5579178,5583266,5587362,5587366,6357326,6357366,6357370,6422826,6422830,6422834,6426922,6426926,6426930,6488362,6488366,6488370,6488438,6488442,6492462,6492466,6492482,6492522,6492530,6492534,6492538,6492550,6492570,6492574,6492578,6496554,6496558]
def lb51 : Array Nat := #[6496562,6496630,6496634,6558058,6558066,6558070,6558074,6558114,6562186,6562214,6562218,6566250,6566262,6566266,6566270,6566274,6566286,6566294,6566306,6623650,6627754,6631842,6635938,6635942,7405866,7405894,7471402,7471406,7471410,7471478,7471482,7471498]
def lb52 : Array Nat := #[7471526,7475498,7475502,7475506,7475510,7475518,7536938,7536942,7536946,7537042,7537058,7541034,7541038,7541042,7541098,7541106,7541110,7541114,7541118,7541122,7541126,7541154,7545130,7545134,7545138,7545206,7545210,7602538,7602550,7602554,7602558,7602562]
def lb53 : Array Nat := #[7606634,7606638,7606646,7606650,7606654,7606658,7606662,7606690,7610742,7610746,7610770,7610790,7610794,7614826,7614834,7614838,7614842,7614846,7614850,7614854,7614862,7614866,7614874,7614878,7614882,7672226,7676322,7676326,7676330,7680418,7684514,7684518]
def lb54 : Array Nat := #[7684522,4499714466,4499771810,4499780002,4499784098,4501602678,4501602682,4503900522,4566823294,4566823298,4567728502,4567728506,4568711542,4568711546,4568842614,4568842618,4569891190,4569891194,4570874230,4570874234,4570943850,4571017590,4571017594,4576321954,4577309090,4578357666,4579328418,4579467682,4579471778,4631761278,4631761282,4637983142]
def lb55 : Array Nat := #[4638048674,4638196134,4638196138,4639097250,4639175074,4640149922,4640215458,4640223650,4641198498,4641264034,4641272226,4641329570,4641337762,4641341858,4642242978,4642247074,4642312610,4642320802,4642390434,4643369378,4646437282,4646515106,4647420278,4647420282,4647485858,4648403318,4648403322,4648534378,4648534390,4648534394,4648538474,4649451894]
def lb56 : Array Nat := #[4649451898,4649582954,4649582966,4649582970,4649587050,4650566006,4650566010,4650631586,4698943906,4702151074,4710539682,4711596450,4714733986,4715786658,4717740450,4718866850,4719907234,4719911338,4719915426,4720890274,4720955810,4720964002,4721934754,4722004386,4722012578,5436019062,5436019066,5436084598,5436084602,5439164790,5439164794,5439230326]
def lb57 : Array Nat := #[5439230330,5570302326,5570302330,5573448054,5573448058,5574431082,5574566306,5577712034,5637349678,5637349682,5639446826,5640425774,5640425778,5641535906,5641543982,5641543986,5641675170,5644615982,5644615986,5644681634,5644820898,5645730094,5645730098,5645734190,5645734194,5645865382,5645865386,5649924514,5649994102,5649994106,5650002338,5650063778]
def lb58 : Array Nat := #[5653070242,5653148010,5653148066,5653209506,5704520054,5704520058,5704528282,5704528286,5707665798,5708710262,5708710266,5708722538,5708722542,5708722546,5708784034,5710741878,5710741882,5711790498,5711855978,5711868266,5712916842,5712916850,5717098870,5717098874,5717102954,5717102962,5717102982,5717172642,5717950838,5717950842,5720113526,5720113530]
def lb59 : Array Nat := #[5720179106,5720244586,5720248682,5721366946,5724373410,5771694502,5771694506,5771698594,5774844326,5774844330,5774848418,5775892898,5775901090,5778977186,5780083114,5783241126,5784281506,5784289698,5786386850,5787423138,5787435426,5788340642,5788471714,5788471718,5788475810,5788475814,5788479906,5789389218,5790437794,5790568866,5790577058,5791482274]
def lb60 : Array Nat := #[5791617442,5791621542,5791621546,5791625634,5793583522,5793649058,5793657250,5795676578,6719471918,6719471922,6719476014,6719476018,6723805602,6726889834,6778261878,6778261882,6778270070,6778270074,6784561526,6784561530,6786646390,6786646394,6788678006,6788678010,6790844778,6790844786,6790844806,6793990506,6794973546,6794977654,6794977658,6795886966]
def lb61 : Array Nat := #[6795886970,6796018038,6796018042,6796022122,6797070698,6798049654,6798049658,6798119274,6798119286,6798119290,6845440418,6848590242,6849634722,6853824938,6858023330,6858031522,6860128674,6861177250,6862213542,6862217634,6862217638,6862221730,6863131042,6865224098,6865363366,6865367458,6866350498,6867325346,6867390882,6867399074,6868373922,6868439458]
def lb62 : Array Nat := #[6868447650,6869418402,6869496226,7650677110,7650677114,7653822838,7653822842,7653900710,7717855650,7717863842,7718834594,7718842786,7719883170,7719891362,7719960994,7720931746,7720939938,7720997282,7721001378,7721005474,7721009570,7785877806,7785877810,7785881902,7785881906,7790068014,7790068018,7790076206,7790076210,7792169322,7792243054,7797547426]
def lb63 : Array Nat := #[7797551522,7798325546,7800553890,7800697250,7852986750,7852986754,7852986758,7853060458,7853060466,7857176938,7857185142,7857185146,7857254762,7857254770,7859274146,7861449078,7861449082,7862497698,7863546274,7864451446,7864451450,7864594850,7865434486,7865434490,7866483062,7866483066,7867597174,7867597178,7867662754,7867740578,7871857058,7920165286]
def lb64 : Array Nat := #[7920169378,7923376546,7924429218,7924433314,7927566762,7931765154,7932744098,7932821922,7935955366,7935959458,7937012130,7937921442,7938965922,7938970018,7940092322,7941140898,7942189474,7943238050,4750438646178,4753659871650,4893444481442,5858682667426,5858682814882,5859812123042,5978941899170,5991899144610,5996121768354,6000350667170,6007787168162,7029994357110,7029994357114,7078453526946]
def lb65 : Array Nat := #[7093541478818,7095633396130,7099862294946,7100931842466,7103083520418,7903087247778,8183342104994,8183406207394,8191932039586,8203589198242,8206810423714]
def labelsGet (i : Nat) : Option Nat :=
 if i<1056 then
  if i<512 then
   if i<256 then
    if i<128 then
     if i<64 then
      if i<32 then
       lb0[(i-0)]?
      else
       lb1[(i-32)]?
     else
      if i<96 then
       lb2[(i-64)]?
      else
       lb3[(i-96)]?
    else
     if i<192 then
      if i<160 then
       lb4[(i-128)]?
      else
       lb5[(i-160)]?
     else
      if i<224 then
       lb6[(i-192)]?
      else
       lb7[(i-224)]?
   else
    if i<384 then
     if i<320 then
      if i<288 then
       lb8[(i-256)]?
      else
       lb9[(i-288)]?
     else
      if i<352 then
       lb10[(i-320)]?
      else
       lb11[(i-352)]?
    else
     if i<448 then
      if i<416 then
       lb12[(i-384)]?
      else
       lb13[(i-416)]?
     else
      if i<480 then
       lb14[(i-448)]?
      else
       lb15[(i-480)]?
  else
   if i<768 then
    if i<640 then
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
     if i<704 then
      if i<672 then
       lb20[(i-640)]?
      else
       lb21[(i-672)]?
     else
      if i<736 then
       lb22[(i-704)]?
      else
       lb23[(i-736)]?
   else
    if i<896 then
     if i<832 then
      if i<800 then
       lb24[(i-768)]?
      else
       lb25[(i-800)]?
     else
      if i<864 then
       lb26[(i-832)]?
      else
       lb27[(i-864)]?
    else
     if i<960 then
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
  if i<1568 then
   if i<1312 then
    if i<1184 then
     if i<1120 then
      if i<1088 then
       lb33[(i-1056)]?
      else
       lb34[(i-1088)]?
     else
      if i<1152 then
       lb35[(i-1120)]?
      else
       lb36[(i-1152)]?
    else
     if i<1248 then
      if i<1216 then
       lb37[(i-1184)]?
      else
       lb38[(i-1216)]?
     else
      if i<1280 then
       lb39[(i-1248)]?
      else
       lb40[(i-1280)]?
   else
    if i<1440 then
     if i<1376 then
      if i<1344 then
       lb41[(i-1312)]?
      else
       lb42[(i-1344)]?
     else
      if i<1408 then
       lb43[(i-1376)]?
      else
       lb44[(i-1408)]?
    else
     if i<1504 then
      if i<1472 then
       lb45[(i-1440)]?
      else
       lb46[(i-1472)]?
     else
      if i<1536 then
       lb47[(i-1504)]?
      else
       lb48[(i-1536)]?
  else
   if i<1824 then
    if i<1696 then
     if i<1632 then
      if i<1600 then
       lb49[(i-1568)]?
      else
       lb50[(i-1600)]?
     else
      if i<1664 then
       lb51[(i-1632)]?
      else
       lb52[(i-1664)]?
    else
     if i<1760 then
      if i<1728 then
       lb53[(i-1696)]?
      else
       lb54[(i-1728)]?
     else
      if i<1792 then
       lb55[(i-1760)]?
      else
       lb56[(i-1792)]?
   else
    if i<1952 then
     if i<1888 then
      if i<1856 then
       lb57[(i-1824)]?
      else
       lb58[(i-1856)]?
     else
      if i<1920 then
       lb59[(i-1888)]?
      else
       lb60[(i-1920)]?
    else
     if i<2016 then
      if i<1984 then
       lb61[(i-1952)]?
      else
       lb62[(i-1984)]?
     else
      if i<2048 then
       lb63[(i-2016)]?
      else
       if i<2080 then
        lb64[(i-2048)]?
       else
        lb65[(i-2080)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 12)) % 4096)).getD 0
def vb0 : Array View := #[
⟨w 903,⟨4,by decide⟩,w 767,[w 310,w 211,w 151],3,hints 0x45f45846453b45f458464⟩,
⟨w 799,⟨64,by decide⟩,w 605,[w 212,w 286,w 244],3,hints 0x24ff4fd5025964ff4fd502⟩,
⟨w 802,⟨68,by decide⟩,w 711,[w 400,w 153,w 382],3,hints 0x34b24b44b257d4b24b44b2⟩,
⟨w 708,⟨5,by decide⟩,w 848,[w 450,w 311,w 157],3,hints 0x446b46746f54546b46746f⟩,
⟨w 954,⟨4,by decide⟩,w 762,[w 205,w 101,w 212],3,hints 0x54083fd40b4f34083fd40b⟩,
⟨w 702,⟨64,by decide⟩,w 816,[w 209,w 227,w 284],3,hints 0x6516514517576516514517⟩,
⟨w 806,⟨4,by decide⟩,w 921,[w 309,w 91,w 337],3,hints 0x747a47447c53b47a47447c⟩,
⟨w 704,⟨36,by decide⟩,w 732,[w 276,w 217,w 183],3,hints 0x840a40840b4ac40a40840b⟩,
⟨w 770,⟨8,by decide⟩,w 692,[w 396,w 341,w 296],3,hints 0x93a63973a64e53a63973a6⟩,
⟨w 783,⟨37,by decide⟩,w 817,[w 356,w 217,w 221],3,hints 0xa40a40940b4c040a40940b⟩,
⟨w 785,⟨64,by decide⟩,w 716,[w 298,w 210,w 239],3,hints 0xb4b14af4b25b14b14af4b2⟩,
⟨w 701,⟨1,by decide⟩,w 536,[w 293,w 97,w 370],3,hints 0xc41841141b4ce41841141b⟩,
⟨w 672,⟨0,by decide⟩,w 484,[w 402,w 175,w 404],3,hints 0xd44e43e45254e44e43e452⟩,
⟨w 709,⟨64,by decide⟩,w 745,[w 336,w 163,w 334],3,hints 0xe4c34c24c54ed4c34c24c5⟩,
⟨w 916,⟨8,by decide⟩,w 952,[w 424,w 470,w 158],3,hints 0xf48b48748d55b48b48748d⟩,
⟨w 736,⟨1,by decide⟩,w 922,[w 188,w 345,w 366],3,hints 0x1041741241b4e641741241b⟩,
⟨w 495,⟨0,by decide⟩,w 532,[w 354,w 416,w 158],3,hints 0x1142c41e43755942c41e437⟩,
⟨w 902,⟨5,by decide⟩,w 911,[w 328,w 330,w 282],3,hints 0x123da3d33dc4ce3da3d33dc⟩,
⟨w 910,⟨5,by decide⟩,w 726,[w 389,w 101,w 318],3,hints 0x134083fe40b5064083fe40b⟩,
⟨w 118,⟨12,by decide⟩,w 929,[w 350,w 85,w 141],3,hints 0x1440a3ff40b4a440a3ff40b⟩,
⟨w 530,⟨1,by decide⟩,w 945,[w 340,w 378,w 184],3,hints 0x1546b46646f51f46b46646f⟩,
⟨w 733,⟨3,by decide⟩,w 934,[w 348,w 368,w 179],3,hints 0x1648247e48453548247e484⟩,
⟨w 854,⟨3,by decide⟩,w 859,[w 188,w 97,w 291],3,hints 0x1741841241b4e641841241b⟩,
⟨w 725,⟨5,by decide⟩,w 918,[w 466,w 320,w 111],3,hints 0x183ea3e83ef5063ea3e83ef⟩,
⟨w 739,⟨2,by decide⟩,w 786,[w 321,w 175,w 158],3,hints 0x1944e44045255a44e440452⟩,
⟨w 494,⟨4,by decide⟩,w 632,[w 322,w 136,w 210],3,hints 0x1a40a3f740b4a040a3f740b⟩,
⟨w 860,⟨0,by decide⟩,w 874,[w 461,w 91,w 353],3,hints 0x1b47a47047c51e47a47047c⟩,
⟨w 782,⟨3,by decide⟩,w 829,[w 372,w 101,w 314],3,hints 0x1c4083fc40b4e64083fc40b⟩,
⟨w 795,⟨5,by decide⟩,w 710,[w 437,w 136,w 301],3,hints 0x1d40a3f840b4b840a3f840b⟩,
⟨w 712,⟨4,by decide⟩,w 514,[w 138,w 206,w 209],3,hints 0x1e4063ff40b5104063ff40b⟩,
⟨w 781,⟨12,by decide⟩,w 951,[w 464,w 343,w 167],3,hints 0x1f40a3ff40b4b940a3ff40b⟩,
⟨w 787,⟨5,by decide⟩,w 488,[w 472,w 97,w 139],3,hints 0x2041841441b50641841441b⟩
]
def vb1 : Array View := #[
⟨w 747,⟨7,by decide⟩,w 771,[w 204,w 419,w 231],3,hints 0x214093ff40b4f54093ff40b⟩,
⟨w 950,⟨5,by decide⟩,w 520,[w 205,w 255,w 476],3,hints 0x224093fd40b4f34093fd40b⟩,
⟨w 110,⟨41,by decide⟩,w 678,[w 290,w 85,w 134],3,hints 0x293e53e33e45663e53e33e4⟩,
⟨w 609,⟨5,by decide⟩,w 773,[w 365,w 317,w 473],3,hints 0x2a3d93d43dc4e63d93d43dc⟩,
⟨w 846,⟨68,by decide⟩,w 772,[w 319,w 471,w 149],3,hints 0x2b4b25024b24b64b25024b2⟩,
⟨w 820,⟨0,by decide⟩,w 953,[w 460,w 211,w 184],3,hints 0x2c45f45646451e45f456464⟩,
⟨w 730,⟨6,by decide⟩,w 760,[w 204,w 201,w 100],3,hints 0x2d4083ff40b4f54083ff40b⟩,
⟨w 856,⟨5,by decide⟩,w 811,[w 289,w 91,w 452],3,hints 0x2e47a47547c54547a47547c⟩,
⟨w 774,⟨10,by decide⟩,w 576,[w 339,w 91,w 299],3,hints 0x2f47a47847c55c47a47847c⟩,
⟨w 942,⟨2,by decide⟩,w 723,[w 410,w 91,w 179],3,hints 0x3047a47247c53447a47247c⟩,
⟨w 643,⟨69,by decide⟩,w 721,[w 413,w 153,w 475],3,hints 0x314c54c74c558a4c54c74c5⟩,
⟨w 729,⟨4,by decide⟩,w 838,[w 422,w 190,w 423],3,hints 0x3249b49749c53b49b49749c⟩,
⟨w 776,⟨5,by decide⟩,w 714,[w 338,w 315,w 380],3,hints 0x3348247f48454548247f484⟩,
⟨w 805,⟨36,by decide⟩,w 620,[w 392,w 385,w 162],3,hints 0x3440a40840b4bf40a40840b⟩,
⟨w 794,⟨5,by decide⟩,w 796,[w 232,w 206,w 469],3,hints 0x3540640040b51940640040b⟩,
⟨w 538,⟨64,by decide⟩,w 717,[w 139,w 391,w 226],3,hints 0x3650b50a50d5a350b50a50d⟩,
⟨w 752,⟨64,by decide⟩,w 756,[w 269,w 170,w 251],3,hints 0x374c44c14c55b14c44c14c5⟩,
⟨w 920,⟨64,by decide⟩,w 722,[w 171,w 235,w 305],3,hints 0x3851c51b51d58551c51b51d⟩,
⟨w 814,⟨4,by decide⟩,w 766,[w 245,w 405,w 313],3,hints 0x3941641541b51941641541b⟩,
⟨w 608,⟨4,by decide⟩,w 821,[w 332,w 97,w 407],3,hints 0x3a41841341b4f341841341b⟩,
⟨w 813,⟨5,by decide⟩,w 779,[w 138,w 443,w 451],3,hints 0x3b4073ff40b5104073ff40b⟩,
⟨w 919,⟨4,by decide⟩,w 915,[w 447,w 237,w 364],3,hints 0x3c41941041b4b841941041b⟩,
⟨w 790,⟨4,by decide⟩,w 759,[w 238,w 442,w 171],3,hints 0x3d4063ff40b5184063ff40b⟩,
⟨w 924,⟨4,by decide⟩,w 791,[w 387,w 224,w 139],3,hints 0x3e4083fd40b5054083fd40b⟩,
⟨w 891,⟨4,by decide⟩,w 940,[w 376,w 229,w 170],3,hints 0x3f40a3f740b4b740a3f740b⟩,
⟨w 853,⟨7,by decide⟩,w 901,[w 403,w 335,w 100],3,hints 0x4041841541b4f641841541b⟩,
⟨w 610,⟨13,by decide⟩,w 650,[w 351,w 85,w 260],3,hints 0x4140a40040b4ba40a40040b⟩,
⟨w 837,⟨66,by decide⟩,w 834,[w 111,w 326,w 323],3,hints 0x4250c50a50d58550c50a50d⟩,
⟨w 819,⟨12,by decide⟩,w 720,[w 294,w 448,w 247],3,hints 0x4341941541b4ba41941541b⟩,
⟨w 908,⟨6,by decide⟩,w 677,[w 331,w 333,w 111],3,hints 0x444083ff40b5074083ff40b⟩,
⟨w 887,⟨7,by decide⟩,w 885,[w 292,w 201,w 234],3,hints 0x4540840040b50840840040b⟩,
⟨w 827,⟨8,by decide⟩,w 828,[w 374,w 375,w 141],3,hints 0x463ca3b23cb4a23ca3b23cb⟩
]
def vb2 : Array View := #[
⟨w 504,⟨66,by decide⟩,w 842,[w 100,w 273,w 377],3,hints 0x475014fd5025765014fd502⟩,
⟨w 875,⟨12,by decide⟩,w 893,[w 347,w 379,w 151],3,hints 0x4849b49949c53f49b49949c⟩,
⟨w 508,⟨69,by decide⟩,w 872,[w 381,w 358,w 149],3,hints 0x494c550d4c54c94c550d4c5⟩,
⟨w 865,⟨36,by decide⟩,w 824,[w 280,w 386,w 163],3,hints 0x4a41941841b4c041941841b⟩,
⟨w 705,⟨2,by decide⟩,w 941,[w 390,w 357,w 349],3,hints 0x4b47a47247c55a47a47247c⟩,
⟨w 545,⟨5,by decide⟩,w 543,[w 462,w 190,w 324],3,hints 0x4c49b49849c54549b49849c⟩,
⟨w 933,⟨12,by decide⟩,w 548,[w 359,w 360,w 157],3,hints 0x4d49b49949c54749b49949c⟩,
⟨w 553,⟨8,by decide⟩,w 742,[w 362,w 363,w 369],3,hints 0x4e3ef3e73ef4ce3ef3e73ef⟩,
⟨w 554,⟨7,by decide⟩,w 581,[w 371,w 283,w 157],3,hints 0x4f482480484546482480484⟩,
⟨w 575,⟨6,by decide⟩,w 573,[w 268,w 388,w 151],3,hints 0x5047a47647c53d47a47647c⟩,
⟨w 571,⟨64,by decide⟩,w 843,[w 77,w 38,w 72,w 74],5,hints 0x5d4b14af4b24fd4b14af4b25764b14af4b24fd4b14af4b2⟩,
⟨w 564,⟨4,by decide⟩,w 769,[w 66,w 40,w 39,w 38],5,hints 0x6a40a40840a3ff40a40840b4a040a40840a3ff40a40840b⟩,
⟨w 512,⟨5,by decide⟩,w 501,[w 78,w 40,w 73,w 65],5,hints 0x7740a40940a3ff40a40940b4b840a40940a3ff40a40940b⟩,
⟨w 492,⟨5,by decide⟩,w 490,[w 79,w 70,w 39,w 62],5,hints 0x8440a40840a40040a40840b4b840a40840a40040a40840b⟩,
⟨w 483,⟨9,by decide⟩,w 529,[w 106,w 118,w 110,w 103],5,hints 0x8b40a3a73dd3a63a63a63a64a440a3a73dd3a63a63a63a6⟩,
⟨w 480,⟨64,by decide⟩,w 479,[w 68,w 37,w 80,w 58],5,hints 0x984c44c14c550a4c44c14c55854c44c14c550a4c44c14c5⟩,
⟨w 524,⟨4,by decide⟩,w 523,[w 56,w 55,w 60,w 37],5,hints 0xa540a40840a3ff40a40840b4b740a40840a3ff40a40840b⟩,
⟨w 516,⟨4,by decide⟩,w 845,[w 69,w 61,w 57,w 75],5,hints 0xb241941841941541941841b4b841941841941541941841b⟩,
⟨w 881,⟨10,by decide⟩,w 687,[w 202,w 279,w 185,w 182],4,hints 0xb53ef3cc3dd3cb3cb3cb3cb4e63ef3cc3dd3cb3cb3cb3cb⟩,
⟨w 43,⟨6,by decide⟩,w 491,[w 277,w 187,w 186,w 189],4,hints 0xb83c847a3c83b23cb3bc3cb4b23c847a3c83b23cb3bc3cb⟩,
⟨w 657,⟨10,by decide⟩,w 655,[w 265,w 176,w 191,w 192],4,hints 0xbb3cc49b3cc3cb3cb3cb3cb4f33cc49b3cc3cb3cb3cb3cb⟩,
⟨w 944,⟨36,by decide⟩,w 906,[w 87,w 125,w 63,w 88],4,hints 0xc83ca3c83cb4643ca3c83cb4ac3ca3c83cb4643ca3c83cb⟩,
⟨w 658,⟨1,by decide⟩,w 698,[w 325,w 193,w 194,w 195],4,hints 0xcb3a73a13a33973993a63a64ce3a73a13a33973993a63a6⟩,
⟨w 738,⟨34,by decide⟩,w 684,[w 94,w 122,w 64,w 109],4,hints 0xd83ef3cc3dd3cb3cb3cb3cb3d03ef3cc3dd3cb3cb3cb3cb⟩,
⟨w 798,⟨36,by decide⟩,w 611,[w 200,w 142,w 146,w 197],4,hints 0xdd3a63ca3a63a43a63a53a64ac3a63ca3a63a43a63a53a6⟩,
⟨w 775,⟨32,by decide⟩,w 676,[w 207,w 216,w 196,w 303],4,hints 0xe03ca3ec3ca3c43cb3c93cb4c03ca3ec3ca3c43cb3c93cb⟩,
⟨w 613,⟨4,by decide⟩,w 748,[w 18,w 4,w 17,w 24,w 15],7,hints 0x12940a40840a45f40a40840a3ff40a40840b40540a40840b4a040a40840a45f40a40840a3ff40a40840b40540a40840b⟩,
⟨w 731,⟨4,by decide⟩,w 792,[w 43,w 44,w 41,w 36,w 42],7,hints 0x1443ca3c83ca45f3ca3c83ca3b23ca3c83cb3bc3ca3c83cb4a03ca3c83ca45f3ca3c83ca3b23ca3c83cb3bc3ca3c83cb⟩,
⟨w 606,⟨5,by decide⟩,w 627,[w 19,w 4,w 16,w 23,w 14],7,hints 0x18d40a40940a46b40a40940a3ff40a40940b40540a40940b4b840a40940a46b40a40940a3ff40a40940b40540a40940b⟩,
⟨w 870,⟨0,by decide⟩,w 660,[w 116,w 120,w 114,w 108,w 145],6,hints 0x1944f15164f13c23c33c63c73b23b33b63b73cb3cb3cb3cb4e64f14e94f13c23c33c63c73b23b33b63b73cb3cb3cb3cb⟩,
⟨w 592,⟨0,by decide⟩,w 591,[w 121,w 123,w 119,w 107,w 140],6,hints 0x19b4de4ff4de3c43c53c83c93b03b13b43b53cb3cb3cb3cb4ce4de4d14de3c43c53c83c93b03b13b43b53cb3cb3cb3cb⟩,
⟨w 654,⟨0,by decide⟩,w 815,[w 463,w 135,w 401,w 327,w 250],6,hints 0x19c5163c23c642c4303c23c63b23b63cb3cb3bc3c03cb3cb5105163c23c642c4303c23c63b23b63cb3cb3bc3c03cb3cb⟩
]
def vb3 : Array View := #[
⟨w 590,⟨0,by decide⟩,w 621,[w 308,w 137,w 329,w 306,w 242],6,hints 0x19d4ff3c43c844e4503c43c83b03b43cb3cb3ba3be3cb3cb4f34ff3c43c844e4503c43c83b03b43cb3cb3ba3be3cb3cb⟩,
⟨w 618,⟨4,by decide⟩,w 861,[w 126,w 102,w 143,w 105,w 90],6,hints 0x1a43ef3ea3ef45f3ef3ea3ef3e83ef3ea3ef3e93ef3ea3ef4f33ef3ea3ef45f3ef3ea3ef3e83ef3ea3ef3e93ef3ea3ef⟩,
⟨w 630,⟨68,by decide⟩,w 635,[w 31,w 33,w 32,w 28,w 34],6,hints 0x1cc4de4b14b24dc4de4b14b25444de4b14b24dc4de4b14b257d4de4b14b24dc4de4b14b25444de4b14b24dc4de4b14b2⟩,
⟨w 807,⟨0,by decide⟩,w 883,[w 287,w 355,w 271,w 300,w 266],6,hints 0x1cd3ca4af3ca48b3ca48c3ca3ae3cb3af3cb3b83cb3b93cb4a03ca4af3ca48b3ca48c3ca3ae3cb3af3cb3b83cb3b93cb⟩,
⟨w 603,⟨32,by decide⟩,w 607,[w 51,w 52,w 81,w 48,w 53],6,hints 0x1e13a63ca3a64af3a63ca3a63a13a63a23a63a43a63a53a64ac3a63ca3a64af3a63ca3a63a13a63a23a63a43a63a53a6⟩,
⟨w 679,⟨2,by decide⟩,w 689,[w 104,w 54,w 156,w 49,w 128],6,hints 0x1e84f140840947a47b4084093fb3fc40b40b40340440b40b4e64f140840947a47b4084093fb3fc40b40b40340440b40b⟩,
⟨w 839,⟨0,by decide⟩,w 700,[w 92,w 54,w 113,w 82,w 86],6,hints 0x1f14f140640745f4604064073fb3fc40b40b40340440b40b4e64f140640745f4604064073fb3fc40b40b40340440b40b⟩,
⟨w 800,⟨0,by decide⟩,w 663,[w 93,w 115,w 112,w 49,w 95],6,hints 0x1fa4de40840947a47b4084093f93fa40b40b40140240b40b4ce4de40840947a47b4084093f93fa40b40b40140240b40b⟩,
⟨w 641,⟨0,by decide⟩,w 681,[w 84,w 76,w 59,w 67,w 83,w 71],8,hints 0x2073a63ca3a64af3a63ca3a63a13a63a23a63a43a63a53a63973a63983a639a3a639c3a63a13a63a23a63a43a63a53a64a03a63ca3a64af3a63ca3a63a13a63a23a63a43a63a53a63973a63983a639a3a639c3a63a13a63a23a63a43a63a53a6⟩,
⟨w 928,⟨0,by decide⟩,w 754,[w 30,w 25,w 11,w 8,w 13,w 20],8,hints 0x2534de4ff4de3c43c53c83c944e44f4504513c43c53c83c93b03b13b43b53cb3cb3cb3cb3ba3bb3be3bf3cb3cb3cb3cb4ce4de4d14de3c43c53c83c944e44f4504513c43c53c83c93b03b13b43b53cb3cb3cb3cb3ba3bb3be3bf3cb3cb3cb3cb⟩,
⟨w 522,⟨0,by decide⟩,w 542,[w 29,w 26,w 12,w 9,w 10,w 21],8,hints 0x29f4f15164f13c23c33c63c742c42d4304313c23c33c63c73b23b33b63b73cb3cb3cb3cb3bc3bd3c03c13cb3cb3cb3cb4e64f14e94f13c23c33c63c742c42d4304313c23c33c63c73b23b33b63b73cb3cb3cb3cb3bc3bd3c03c13cb3cb3cb3cb⟩,
⟨w 634,⟨0,by decide⟩,w 550,[w 6,w 1,w 7,w 2,w 0,w 3,w 5],10,hints 0x32b3a63ca3a64af3a63ca3a63a13a63a23a63a43a63a53a642c3a63ca3a64303a63ca3a63a13a63a23a63a43a63a53a63973a63983a639a3a639c3a63a13a63a23a63a43a63a53a639d3a639e3a639f3a63a03a63a13a63a23a63a43a63a53a64a03a63ca3a64af3a63ca3a63a13a63a23a63a43a63a53a642c3a63ca3a64303a63ca3a63a13a63a23a63a43a63a53a63973a63983a639a3a639c3a63a13a63a23a63a43a63a53a639d3a639e3a639f3a63a03a63a13a63a23a63a43a63a53a6⟩
]
def viewsGet (i : Nat) : Option View :=
 if i<64 then
  if i<32 then
   vb0[(i-0)]?
  else
   vb1[(i-32)]?
 else
  if i<96 then
   vb2[(i-64)]?
  else
   vb3[(i-96)]?
def nb0 : Array Node := #[
⟨0,3,[w 310,w 211,w 151],hints 0x45856e45857653b53b57656e57645853b45845f53b45f54056e54454053b54045f56e45f54045846445f57646445f45845f540576540⟩,
⟨1,3,[w 212,w 286,w 244],hints 0x4fd5b24fd5b65965965b65b25b64fd5964fd4ff5964ff5995b259b5995965994ff5b24ff5994fd5024ff5b65024ff4fd4ff5995b6599⟩,
⟨2,3,[w 400,w 153,w 382],hints 0x4b45b34b457e57d57d57e5b35784b457d4b44b25b34b25b857d57d5b85b35b84b257d4b24b24b44b25b857e57e5b84b44b34b257e4b2⟩,
⟨3,3,[w 450,w 311,w 157],hints 0x46758046758554554558558058546754546746b54546b54858054954854554846b58046b54846746f46b58546f46b46746b548585548⟩,
⟨4,3,[w 205,w 101,w 212],hints 0x3fd5903fd5964f34f35965905963fd4f33fd4084f34084fd5905024fd4f34fd4085904084fd3fd40b40859640b4083fd4084fd5964fd⟩,
⟨5,3,[w 209,w 227,w 284],hints 0x5145b35145b45765765b45b35b451457651451657651657a5b357d57a57657a5165b351657a5145175165b451751651451657a5b457a⟩,
⟨6,3,[w 309,w 91,w 337],hints 0x47459047459653b53b59659059647453b47447a53b47a54059054454053b54047a59047a54047447c47a59647c47a47447a540596540⟩,
⟨7,3,[w 276,w 217,w 183],hints 0x4084fb4084fd4ac4ac4fd4fb4fd4084ac40840a4ac40a4b14fb4b24b14ac4b140a4fb40a4b140840b40a4fd40b40a40840a4b14fd4b1⟩,
⟨8,3,[w 396,w 341,w 296],hints 0x3975af3975b34e54e55b35af5b33974e53973a64e53a64f15af4f14f14e54f13a65af3a64f13973a53a65b33a63a63973a64f15b34f1⟩,
⟨9,3,[w 356,w 217,w 221],hints 0x4094fb4094fe4c04c04fe4fb4fe4094c040940a4c040a4c44fb4c54c44c04c440a4fb40a4c440940b40a4fe40b40a40940a4c44fe4c4⟩,
⟨10,3,[w 298,w 210,w 239],hints 0x4af5bf4af5c25b15b15c25bf5c24af5b14af4b15b14b15b85bf5b95b85b15b84b15bf4b15b84af4b24b15c24b24b14af4b15b85c25b8⟩,
⟨11,3,[w 293,w 97,w 370],hints 0x41159f4115a04ce4ce5a059f5a04114ce4114184ce4184d959f4de4d94ce4d941859f4184d941141b4185a041b4184114184d95a04d9⟩,
⟨12,3,[w 402,w 175,w 404],hints 0x43e5ae43e5b254e54e5b25ae5b243e54e43e44e54e44e5555ae55755554e55544e5ae44e55543e45244e5b245244e43e44e5555b2555⟩,
⟨13,3,[w 336,w 163,w 334],hints 0x4c24fd4c24ff4ed4ed4ff4fd4ff4c24ed4c24c34ed4c34ef4fd4f14ef4ed4ef4c34fd4c34ef4c24c54c34ff4c54c34c24c34ef4ff4ef⟩,
⟨14,3,[w 424,w 470,w 158],hints 0x4875af4875b355b55b5b35af5b348755b48748b55b48b5605af56156055b56048b5af48b56048748d48b5b348d48b48748b5605b3560⟩,
⟨15,3,[w 188,w 345,w 366],hints 0x4125804125844e64e65845805844124e64124174e64174ec5804f14ec4e64ec4175804174ec41241b41758441b4174124174ec5844ec⟩,
⟨16,3,[w 354,w 416,w 158],hints 0x41e5ad41e5b35595595b35ad5b341e55941e42c55942c5605ad56156055956042c5ad42c56041e43742c5b343742c41e42c5605b3560⟩,
⟨17,3,[w 328,w 330,w 282],hints 0x3d359f3d35a34ce4ce5a359f5a33d34ce3d33da4ce3da4dc59f4de4dc4ce4dc3da59f3da4dc3d33dc3da5a33dc3da3d33da4dc5a34dc⟩,
⟨18,3,[w 389,w 101,w 318],hints 0x3fe5903fe5975065065975905973fe5063fe40850640850a59050d50a50650a40859040850a3fe40b40859740b4083fe40850a59750a⟩,
⟨19,3,[w 350,w 85,w 141],hints 0x3ff5733ff5764a44a45765735763ff4a43ff40a4a440a4b15734b24b14a44b140a57340a4b13ff40b40a57640b40a3ff40a4b15764b1⟩,
⟨20,3,[w 340,w 378,w 184],hints 0x46656f46657451f51f57456f57446651f46646b51f46b52756f52f52751f52746b56f46b52746646f46b57446f46b46646b527574527⟩,
⟨21,3,[w 348,w 368,w 179],hints 0x47e59147e59453553559459159447e53547e48253548253659153953653553648259148253647e48448259448448247e482536594536⟩,
⟨22,3,[w 188,w 97,w 291],hints 0x41259f4125a14e64e65a159f5a14124e64124184e64184ed59f4f14ed4e64ed41859f4184ed41241b4185a141b4184124184ed5a14ed⟩,
⟨23,3,[w 466,w 320,w 111],hints 0x3e85803e85855065065855805853e85063e83ea5063ea50a58050d50a50650a3ea5803ea50a3e83ef3ea5853ef3ea3e83ea50a58550a⟩,
⟨24,3,[w 321,w 175,w 158],hints 0x4405ae4405b355a55a5b35ae5b344055a44044e55a44e5605ae56156055a56044e5ae44e56044045244e5b345244e44044e5605b3560⟩,
⟨25,3,[w 322,w 136,w 210],hints 0x3f75be3f75bf4a04a05bf5be5bf3f74a03f740a4a040a4b15be4b24b14a04b140a5be40a4b13f740b40a5bf40b40a3f740a4b15bf4b1⟩,
⟨26,3,[w 461,w 91,w 353],hints 0x47059047059251e51e59259059247051e47047a51e47a52759052f52751e52747a59047a52747047c47a59247c47a47047a527592527⟩,
⟨27,3,[w 372,w 101,w 314],hints 0x3fc5903fc5954e64e65955905953fc4e63fc4084e64084ed5904f14ed4e64ed4085904084ed3fc40b40859540b4083fc4084ed5954ed⟩,
⟨28,3,[w 437,w 136,w 301],hints 0x3f85be3f85c04b84b85c05be5c03f84b83f840a4b840a4c45be4c54c44b84c440a5be40a4c43f840b40a5c040b40a3f840a4c45c04c4⟩,
⟨29,3,[w 138,w 206,w 209],hints 0x3ff56e3ff57651051057656e5763ff5103ff40651040651456e51751451051440656e4065143ff40b40657640b4063ff406514576514⟩,
⟨30,3,[w 464,w 343,w 167],hints 0x3ff5833ff5854b94b95855835853ff4b93ff40a4b940a4c45834c54c44b94c440a58340a4c43ff40b40a58540b40a3ff40a4c45854c4⟩,
⟨31,3,[w 472,w 97,w 139],hints 0x41459f4145a35065065a359f5a341450641441850641850a59f50d50a50650a41859f41850a41441b4185a341b41841441850a5a350a⟩
]
def nb1 : Array Node := #[
⟨32,3,[w 204,w 419,w 231],hints 0x3ff5823ff5854f54f55855825853ff4f53ff4094f54094fe5825024fe4f54fe4095824094fe3ff40b40958540b4093ff4094fe5854fe⟩,
⟨33,3,[w 205,w 255,w 476],hints 0x3fd59f3fd5a34f34f35a359f5a33fd4f33fd4094f34094fe59f5024fe4f34fe40959f4094fe3fd40b4095a340b4093fd4094fe5a34fe⟩,
⟨34,1,[w 85,w 614],hints 0x1001001001⟩,
⟨34,2,[w 703,w 85,w 134],hints 0x3e456656a3e43e55660233e556b3e4⟩,
⟨34,2,[w 788,w 85,w 134],hints 0x3e65665655663e55663e63e53e43e4⟩,
⟨34,2,[w 85,w 134,w 900],hints 0x5663e53e356a3e43e43e35645653e3⟩,
⟨34,1,[w 899,w 134],hints 0x1001001001⟩,
⟨34,2,[w 737,w 85,w 134],hints 0x3e356656a3e35643e50273e33e43e4⟩,
⟨34,3,[w 290,w 85,w 134],hints 0x3e33e63e35675665665673e65693e35663e33e55683e50285665660265685643e55663e502556b56b3e53e33e33e556b3e40243e33e4⟩,
⟨35,3,[w 365,w 317,w 473],hints 0x3d45803d45854e64e65855805853d44e63d43d94e63d94ee5804f14ee4e64ee3d95803d94ee3d43dc3d95853dc3d93d43d94ee5854ee⟩,
⟨36,3,[w 319,w 471,w 149],hints 0x5025045025b64b64b65b65045035024b65024b24b64b25b85045045b84b64b54b25044b24b25b64b25b85025025b85b65b84b25024b2⟩,
⟨37,3,[w 460,w 211,w 184],hints 0x45656e45657451e51e57456e57445651e45645f51e45f52756e52f52751e52745f56e45f52745646445f57446445f45645f527574527⟩,
⟨38,3,[w 204,w 201,w 100],hints 0x3ff5703ff5764f54f55765705763ff4f53ff4084f54084fd5705024fd4f54fd4085704084fd3ff40b40857640b4083ff4084fd5764fd⟩,
⟨39,3,[w 289,w 91,w 452],hints 0x47559047559754554559759059747554547547a54547a54859054954854554847a59047a54847547c47a59747c47a47547a548597548⟩,
⟨40,3,[w 339,w 91,w 299],hints 0x47859047859855c55c59859059847855c47847a55c47a56059056156055c56047a59047a56047847c47a59847c47a47847a560598560⟩,
⟨41,3,[w 410,w 91,w 179],hints 0x47259047259453453459459059447253447247a53447a53659053953653453647a59047a53647247c47a59447c47a47247a536594536⟩,
⟨42,3,[w 413,w 153,w 475],hints 0x4c75b34c758b58a58a58b5b35864c758a4c74c55b34c55b858a58a5b85b35b84c558a4c54c54c74c55b858b58b5b84c74c64c558b4c5⟩,
⟨43,3,[w 422,w 190,w 423],hints 0x4975be4975bf53b53b5bf5be5bf49753b49749b53b49b5405be54454053b54049b5be49b54049749c49b5bf49c49b49749b5405bf540⟩,
⟨44,3,[w 338,w 315,w 380],hints 0x47f59f47f5a35455455a359f5a347f54547f48254548254859f54954854554848259f48254847f4844825a348448247f4825485a3548⟩,
⟨45,3,[w 392,w 385,w 162],hints 0x40850940850a4bf4bf50a50950a4084bf40840a4bf40a4c45094c54c44bf4c440a50940a4c440840b40a50a40b40a40840a4c450a4c4⟩,
⟨46,3,[w 232,w 206,w 469],hints 0x40056e40057751951957756e57740051940040651940651b56e51d51b51951b40656e40651b40040b40657740b40640040651b57751b⟩,
⟨47,3,[w 139,w 391,w 226],hints 0x50a5b250a5b65a35a35b65b25b650a5a350a50b5a350b5a45b25a65a45a35a450b5b250b5a450a50d50b5b650d50b50a50b5a45b65a4⟩,
⟨48,3,[w 269,w 170,w 251],hints 0x4c15c44c15c55b15b15c55c45c54c15b14c14c45b14c45b85c45b95b85b15b84c45c44c45b84c14c54c45c54c54c44c14c45b85c55b8⟩,
⟨49,3,[w 171,w 235,w 305],hints 0x51b5b351b5b45855855b45b35b451b58551b51c58551c5875b358a58758558751c5b351c58751b51d51c5b451d51c51b51c5875b4587⟩,
⟨50,3,[w 245,w 405,w 313],hints 0x41556e41557651951957656e57641551941541651941651a56e51d51a51951a41656e41651a41541b41657641b41641541651a57651a⟩,
⟨51,3,[w 332,w 97,w 407],hints 0x41359f4135a24f34f35a259f5a24134f34134184f34184fd59f5024fd4f34fd41859f4184fd41341b4185a241b4184134184fd5a24fd⟩,
⟨52,3,[w 138,w 443,w 451],hints 0x3ff5803ff5855105105855805853ff5103ff4075104075155805175155105154075804075153ff40b40758540b4073ff407515585515⟩,
⟨53,3,[w 447,w 237,w 364],hints 0x4105be4105bf4b84b85bf5be5bf4104b84104194b84194c35be4c54c34b84c34195be4194c341041b4195bf41b4194104194c35bf4c3⟩,
⟨54,3,[w 238,w 442,w 171],hints 0x3ff57f3ff58551851858557f5853ff5183ff40651840651b57f51d51b51851b40657f40651b3ff40b40658540b4063ff40651b58551b⟩,
⟨55,3,[w 387,w 224,w 139],hints 0x3fd59e3fd5a35055055a359e5a33fd5053fd40850540850a59e50d50a50550a40859e40850a3fd40b4085a340b4083fd40850a5a350a⟩,
⟨56,3,[w 376,w 229,w 170],hints 0x3f75c33f75c44b74b75c45c35c43f74b73f740a4b740a4c45c34c54c44b74c440a5c340a4c43f740b40a5c440b40a3f740a4c45c44c4⟩,
⟨57,3,[w 403,w 335,w 100],hints 0x4155714155764f64f65765715764154f64154184f64184fd5715024fd4f64fd4185714184fd41541b41857641b4184154184fd5764fd⟩
]
def nb2 : Array Node := #[
⟨58,3,[w 351,w 85,w 260],hints 0x4005734005774ba4ba5775735774004ba40040a4ba40a4c45734c54c44ba4c440a57340a4c440040b40a57740b40a40040a4c45774c4⟩,
⟨59,3,[w 111,w 326,w 323],hints 0x50a5b350a5b65855855b65b35b650a58550a50c58550c5895b358a58958558950c5b350c58950a50d50c5b650d50c50a50c5895b6589⟩,
⟨60,3,[w 294,w 448,w 247],hints 0x4155734155764ba4ba5765735764154ba4154194ba4194c35734c54c34ba4c34195734194c341541b41957641b4194154194c35764c3⟩,
⟨61,3,[w 331,w 333,w 111],hints 0x3ff5813ff5855075075855815853ff5073ff40850740850a58150d50a50750a40858140850a3ff40b40858540b4083ff40850a58550a⟩,
⟨62,3,[w 292,w 201,w 234],hints 0x40057040057750850857757057740050840040850840850a57050d50a50850a40857040850a40040b40857740b40840040850a57750a⟩,
⟨63,3,[w 374,w 375,w 141],hints 0x3b25723b25764a24a25765725763b24a23b23ca4a23ca4b15724b24b14a24b13ca5723ca4b13b23cb3ca5763cb3ca3b23ca4b15764b1⟩,
⟨64,3,[w 100,w 273,w 377],hints 0x4fd5b34fd5b65765765b65b35b64fd5764fd50157650157c5b357d57c57657c5015b350157c4fd5025015b65025014fd50157c5b657c⟩,
⟨65,3,[w 347,w 379,w 151],hints 0x49957349957653f53f57657357649953f49949b53f49b54057354454053f54049b57349b54049949c49b57649c49b49949b540576540⟩,
⟨66,3,[w 381,w 358,w 149],hints 0x50d50f50d5b64c94c95b650f50e50d4c950d4c54c94c55b850f50f5b84c94c84c550f4c54c55b64c55b850d50d5b85b65b84c550d4c5⟩,
⟨67,3,[w 280,w 386,w 163],hints 0x4184fb4184fd4c04c04fd4fb4fd4184c04184194c04194c34fb4c54c34c04c34194fb4194c341841b4194fd41b4194184194c34fd4c3⟩,
⟨68,3,[w 390,w 357,w 349],hints 0x4725c64725c755a55a5c75c65c747255a47247a55a47a5605c656156055a56047a5c647a56047247c47a5c747c47a47247a5605c7560⟩,
⟨69,3,[w 462,w 190,w 324],hints 0x4985be4985c05455455c05be5c049854549849b54549b5485be54954854554849b5be49b54849849c49b5c049c49b49849b5485c0548⟩,
⟨70,3,[w 359,w 360,w 157],hints 0x49958349958554754758558358549954749949b54749b54858354954854754849b58349b54849949c49b58549c49b49949b548585548⟩,
⟨71,3,[w 362,w 363,w 369],hints 0x3e75be3e75c14ce4ce5c15be5c13e74ce3e73ef4ce3ef4de5be4de4de4ce4de3ef5be3ef4de3e73ee3ef5c13ef3ef3e73ef4de5c14de⟩,
⟨72,3,[w 371,w 283,w 157],hints 0x480582480585546546585582585480546480482546482548582549548546548482582482548480484482585484482480482548585548⟩,
⟨73,3,[w 268,w 388,w 151],hints 0x47657047657653d53d57657057647653d47647a53d47a54057054454053d54047a57047a54047647c47a57647c47a47647a540576540⟩,
⟨74,4,[w 449,w 77,w 38,w 72,w 74],hints 0x4fd5765b64fd4ff57d57a4ff5025024ff57a4b15765b34b14b14fd5b64b14b24b14ff5b35765b35765b64fd5b64fd4af4af5b84b1⟩,
⟨74,4,[w 100,w 77,w 38,w 72,w 74],hints 0x4fd5765b64fd4af5994b64af4af5164b44af5b35765b85765b64fd5b84fd4b24af5b85765b35765b34fd5b64fd5b64ff4af4b14b1⟩,
⟨74,4,[w 227,w 77,w 38,w 72,w 74],hints 0x4fd5765b34fd4af57d4b64af4af5024ff4af4b15765b34b14b14fd3314b24b24b14ff5b35765b35765b64fd5164af5164af5b84b1⟩,
⟨74,4,[w 77,w 38,w 72,w 898,w 74],hints 0x5b35765b35765b35765b65764fd4fd4af57d4b64af57a4af4af57a4af4ff4b44af5b35765b85764b14b15b65b83314af4ff4af501⟩,
⟨74,4,[w 244,w 77,w 38,w 72,w 74],hints 0x4fd5765b64fd4af57d57a4af4af5024b44af4b157632d4b14fd5b64b14b24b24b15015b35765b64fd5b64fd5994af5994af5b84b1⟩,
⟨74,4,[w 77,w 38,w 72,w 74,w 896],hints 0x5765764fd5b65b64fd4fd5b65b64fd4ff4af4af4ff4af57a4b64af4af5024b44af4b14b15b35b832d5b64fd5b84fd4af4ff4af4ff⟩,
⟨74,4,[w 141,w 77,w 38,w 72,w 74],hints 0x5b35765b65764ff5b35764ff5024ff5b64b15765b84b14b15b85b84b15164b14b15015765b35765b34fd4fd4af4af4b15b84b15b8⟩,
⟨74,4,[w 153,w 77,w 38,w 72,w 74],hints 0x4fd5765b34fd4af57d4b64af5024fd4af4b15765b84b14b14fd5b84b14b24b24b157c5b35765b35765b64fd4ff4af5b84b15b84b1⟩,
⟨74,4,[w 183,w 77,w 38,w 72,w 74],hints 0x4fd5b65b64fd57d57a5b34fd5b64fd57a4b15b85b84b14b14fd5b84b15994b14b157c5765764fd5b64fd5b64af4af4b15b84b15b8⟩,
⟨74,4,[w 149,w 77,w 38,w 72,w 74],hints 0x4fd5765b64fd57d5764af4af5024b44af4b15765b84b14b14fd5b84b14b24b24b15015b35765b64fd5b64fd57a4af5b84b15b84b1⟩,
⟨74,4,[w 77,w 38,w 239,w 72,w 74],hints 0x4fd5763365b35765b64fd4af57d4b64af4af5024b44af4af5c25c24af4b15765b84b14b14fd5b84b14b15b85b84b14b24b24b1501⟩,
⟨74,4,[w 77,w 38,w 72,w 74,w 894],hints 0x5765764fd4fd5b35b63364af4ff4ff4af4af57a57a4af4af4ff4ff4af4b15b85b84b14b15b85b84b14b15b85b84b14b24b24b1501⟩,
⟨74,5,[w 77,w 38,w 72,w 74],hints 0x3364fd5b34fd3365b657657605c5b65b35b605b4fd5764fd05a4af5764af05957a5b357d35057a5764b63504af5b34af0584af4fd4af0574ff5b650232e4ff4fd4b432e4af5b64af32d4b15b34b132d5b85765760565b85b35b80554b15764b13314b15b64b13315b84fd4fd0545b85b65b80534b14fd4b10525b84af4b20514b14ff4b236c4b14af4b136c5b84ff501⟩,
⟨75,4,[w 138,w 66,w 40,w 39,w 38],hints 0x3ff4a04ac3ff5024a04fd4a03ff5763ff4fd4b24b24b14f33ff5763ff4b14b14fd3495104a05104a03ff5763ff57640840840a40a⟩,
⟨75,4,[w 66,w 40,w 521,w 39,w 38],hints 0x3ff4a04ac3ff4a056e4a056e3ff5763ff5764084a04a44083ff4084085764fd40840a4f34a040a3ff40a40a5764b140a40840a349⟩,
⟨75,4,[w 101,w 66,w 40,w 39,w 38],hints 0x57d4a04fb4a04084a04a44084fd4084084fd4b24b24b14f54b15763304084fd4084b15904a05904a03ff3ff4084fd4084fd40a40a⟩
]
def nb3 : Array Node := #[
⟨75,4,[w 66,w 40,w 39,w 949,w 38],hints 0x4a04f34a04f33ff4a04ac3ff5763ff4084a04a44084fd4084084fd3ff4084084fd40a4f34a040a4b140a3ff40a33040840a40a4fd⟩,
⟨75,4,[w 457,w 66,w 40,w 39,w 38],hints 0x3ff4f34fb3ff4085024fd4083ff4084084fd4b24b14f33ff5763ff4b14084fd4084b14a04a03ff5763ff5764084fd4084fd40a40a⟩,
⟨75,4,[w 100,w 66,w 40,w 39,w 38],hints 0x3ff4a04ac3ff4084a04a44083ff4084084fd4b24a040a3ff40a40a57640840a40a4fd4f34a05763ff5763ff4fd4084fd4084b140a⟩,
⟨75,4,[w 66,w 136,w 40,w 39,w 38],hints 0x57d4a04ac4ac5024a04a44a44fd5763455be4a05be4a03ff3ff40840840a4b24b140a4b140a40a4b14b140a40a4b14b140a40a4b1⟩,
⟨75,4,[w 66,w 40,w 39,w 925,w 38],hints 0x4f34a04f34a03ff4a04fb3ff5763ff4084a04f34084fd4083ff40834540a4b24b140a4b140a40a4b13ff40a40a4b140840a40a4b1⟩,
⟨75,4,[w 228,w 66,w 40,w 39,w 38],hints 0x3ff4a04ac3ff5024fd4a03ff5763ff4fd40a4b24b140a3ff40a40a4b14b140a40a4b14f34a03ff5763ff57640840840a4b140a4b1⟩,
⟨75,4,[w 141,w 66,w 40,w 39,w 38],hints 0x3ff4f34fb3ff5024f34083ff40840857640a4b14b140a3ff40a40a4b140840a40a4b14a04a05763ff5763ff4fd4084b140a4b140a⟩,
⟨75,4,[w 262,w 66,w 40,w 39,w 38],hints 0x57d5764a04084a04a44084fd4084084fd40a4b24b140a4b140a40a4b140840a40a4b156e4a03ff3ff4084fd4084fd40a4b140a4b1⟩,
⟨75,4,[w 183,w 66,w 40,w 39,w 38],hints 0x57d56e3ff4084fd4fd4083ff4084084fd40a4b14b140a3ff40a40a4b140840a40a4b14a04a05763ff4fd4084fd4084b140a4b140a⟩,
⟨75,5,[w 66,w 40,w 39,w 38],hints 0x693ff56e3ff0685764a04a033357656e4ac3333ff4a03ff0674084f34080664fd4a04a033f4fd4f34a433f4084a04083454fd3ff3ff3454085764080654083ff4080644fd5764fd06340a4a040a0624b14f34b23524b14a04b135240a4f340a3304b13ff3ff33040a57640a06140a3ff40a0604b15764b13494b140840834940a4fd40a05f40a40840a05e4b14fd4b1⟩,
⟨76,4,[w 138,w 78,w 40,w 73,w 65],hints 0x3ff4b84c03ff5024b84fe4b83ff5853ff4fe4c54c54c44f33ff5853ff4c44c44fe3605104b85104b83ff5853ff58540940940a40a⟩,
⟨76,4,[w 78,w 40,w 763,w 73,w 65],hints 0x3ff4b84c03ff4b85804b85803ff5853ff5854094b84b94093ff4094095854fe40940a4f34b840a3ff40a40a5854c440a40940a360⟩,
⟨76,4,[w 255,w 78,w 40,w 73,w 65],hints 0x58a4b84fb4b84094b84b94094fe4094094fe4c54c54c44f54c458534d4094fe4094c459f4b859f4b83ff3ff4094fe4094fe40a40a⟩,
⟨76,4,[w 78,w 40,w 73,w 937,w 65],hints 0x4b84f34b84f33ff4b84c03ff5853ff4094b84b94094fe4094094fe3ff4094094fe40a4f34b840a4c440a3ff40a34d40940a40a4fe⟩,
⟨76,4,[w 746,w 78,w 40,w 73,w 65],hints 0x3ff4f34fb3ff4095024fe4093ff4094094fe4c54c44f33ff5853ff4c44094fe4094c44b84b83ff5853ff5854094fe4094fe40a40a⟩,
⟨76,4,[w 231,w 78,w 40,w 73,w 65],hints 0x3ff4b84c03ff4094b84b94093ff4094094fe4c54b840a3ff40a40a58540940a40a4fe4f34b85853ff5853ff4fe4094fe4094c440a⟩,
⟨76,4,[w 78,w 136,w 40,w 73,w 65],hints 0x58a4b84c04c05024b84b94b94fe5853485be4b85be4b83ff3ff40940940a4c54c440a4c440a40a4c44c440a40a4c44c440a40a4c4⟩,
⟨76,4,[w 78,w 40,w 73,w 936,w 65],hints 0x4f34b84f34b83ff4b84fb3ff5853ff4094b84f34094fe4093ff40934840a4c54c440a4c440a40a4c43ff40a40a4c440940a40a4c4⟩,
⟨76,4,[w 228,w 78,w 40,w 73,w 65],hints 0x3ff4b84c03ff5024fe4b83ff5853ff4fe40a4c54c440a3ff40a40a4c44c440a40a4c44f34b83ff5853ff58540940940a4c440a4c4⟩,
⟨76,4,[w 167,w 78,w 40,w 73,w 65],hints 0x3ff4f34fb3ff5024f34093ff40940958540a4c44c440a3ff40a40a4c440940a40a4c44b84b85853ff5853ff4fe4094c440a4c440a⟩,
⟨76,4,[w 907,w 78,w 40,w 73,w 65],hints 0x58a5854b84094b84b94094fe4094094fe40a4c54c440a4c440a40a4c440940a40a4c45804b83ff3ff4094fe4094fe40a4c440a4c4⟩,
⟨76,4,[w 221,w 78,w 40,w 73,w 65],hints 0x58a5803ff4094fe4fe4093ff4094094fe40a4c44c440a3ff40a40a4c440940a40a4c44b84b85853ff4fe4094fe4094c440a4c440a⟩,
⟨76,5,[w 78,w 40,w 73,w 65],hints 0x763ff5803ff0755854b84b83355855804c03353ff4b83ff0744094f34090734fe4b84b834a4fe4f34b934a4094b84093484fe3ff3ff3484095854090724093ff4090714fe5854fe07040a4b840a06f4c44f34c534c4c44b84c434c40a4f340a34d4c43ff3ff34d40a58540a06e40a3ff40a06d4c45854c43604c440940936040a4fe40a06c40a40940a06b4c44fe4c4⟩,
⟨77,4,[w 232,w 79,w 70,w 39,w 62],hints 0x4004b84bf40050d4b850a4b840057740050a4c54c54c45064005774004c44c450a35a5194b85194b840057740057740840840a40a⟩,
⟨77,4,[w 79,w 70,w 897,w 39,w 62],hints 0x4004b84bf4004b856e4b856e4005774005774084b84ba40840040840857750a40840a5064b840a40040a40a5774c440a40840a35a⟩,
⟨77,4,[w 101,w 79,w 70,w 39,w 62],hints 0x57d4b85094b84084b84ba40850a40840850a4c54c54c45084c457733e40850a4084c45904b85904b840040040850a40850a40a40a⟩,
⟨77,4,[w 79,w 70,w 39,w 690,w 62],hints 0x4b85064b85064004b84bf4005774004084b84ba40850a40840850a40040840850a40a5064b840a4c440a40040a33e40840a40a50a⟩,
⟨77,4,[w 935,w 79,w 70,w 39,w 62],hints 0x40050650940040850d50a40840040840850a4c54c45064005774004c440850a4084c44b84b840057740057740850a40850a40a40a⟩,
⟨77,4,[w 234,w 79,w 70,w 39,w 62],hints 0x4004b84bf4004084b84ba40840040840850a4c54b840a40040a40a57740840a40a50a5064b857740057740050a40850a4084c440a⟩,
⟨77,4,[w 79,w 136,w 70,w 39,w 62],hints 0x57d4b84bf4bf50d4b84ba4ba50a5773485be4b85be4b840040040840840a4c54c440a4c440a40a4c44c440a40a4c44c440a40a4c4⟩,
⟨77,4,[w 79,w 70,w 39,w 932,w 62],hints 0x5064b85064b84004b85094005774004084b850640850a40840040834840a4c54c440a4c440a40a4c440040a40a4c440840a40a4c4⟩,
⟨77,4,[w 637,w 79,w 70,w 39,w 62],hints 0x4004b84bf40050d50a4b840057740050a40a4c54c440a40040a40a4c44c440a40a4c45064b840057740057740840840a4c440a4c4⟩
]
def nb4 : Array Node := #[
⟨77,4,[w 260,w 79,w 70,w 39,w 62],hints 0x40050650940050d50640840040840857740a4c44c440a40040a40a4c440840a40a4c44b84b857740057740050a4084c440a4c440a⟩,
⟨77,4,[w 262,w 79,w 70,w 39,w 62],hints 0x57d5774b84084b84ba40850a40840850a40a4c54c440a4c440a40a4c440840a40a4c456e4b840040040850a40850a40a4c440a4c4⟩,
⟨77,4,[w 162,w 79,w 70,w 39,w 62],hints 0x57d56e40040850a50a40840040840850a40a4c44c440a40040a40a4c440840a40a4c44b84b857740050a40850a4084c440a4c440a⟩,
⟨77,5,[w 79,w 70,w 39,w 62],hints 0x8340056e4000825774b84b835957756e4bf3594004b840008140850640808050a4b84b836650a5064ba3664084b840834850a40040034840857740807f40840040807e50a57750a07d40a4b840a07c4c45064c536a4c44b84c436a40a50640a33e4c440040033e40a57740a07b40a40040a07a4c45774c435a4c440840835a40a50a40a07940a40840a0784c450a4c4⟩,
⟨78,3,[w 892,w 106,w 118,w 103],hints 0x3a74b04b03a740a4b14b140a4b03a73dd3dd3a64a43a93a63a63ff3993a63a63dc3983a6⟩,
⟨78,4,[w 931,w 106,w 118,w 110,w 103],hints 0x3a65763a93a63a74b04b03a73ff3a63993a640a3ad3e23dc3a63983a64b03a73dd3dd4a44a40853a634e3a64b03a74b03a74b140a⟩,
⟨78,4,[w 106,w 118,w 110,w 103,w 761],hints 0x3ad4a43a63d43d43a63a64a43df3a63a74b04b03a73a74b04b03a73ff3a63993a640a40a4a44b13e23d43a63d43a64b03a74b13a7⟩,
⟨78,3,[w 106,w 755,w 110,w 103],hints 0x3a65763a93a63a74b04b03a74b03a63993a64a34b14b140f3dc3a639b3a64b03a73dd3dd⟩,
⟨78,4,[w 927,w 106,w 118,w 110,w 103],hints 0x3a65763a93a63a74b04b03a73ff3a63993a64a34b13ad3d43a63d43a64b03a74b13a74a44a43d43a63d43a60883a733f3a740a40a⟩,
⟨78,4,[w 857,w 106,w 118,w 110,w 103],hints 0x3a64a43df3a63a74b04b03a73ff3a63993a64a34a440a3dc3a63983a64b03a73dd3dd3ad4a45763a65763a657b3a757b3a74b140a⟩,
⟨78,5,[w 106,w 118,w 110,w 103],hints 0x34e3a63ad3a634e5764a44a434e5763ad3a934e3a64a43a633f3a74a43a733f4b03ad4b033f4b04a44b033f3a73ad3a733f4b03ff3ff33f3a73a63a633f3a73ff39933f4b03a63a608a40a4a440a0894b13ad4b10874b14a44b108640a3ad40a34e4b13d43dc34e40a3a63a634e40a3d439834e4b13a63a633f33f4b04b033f40a3a73a733f40a4b03dd33f33f3a73dd⟩,
⟨79,4,[w 449,w 68,w 37,w 80,w 58],hints 0x50a5855b650a50b58a58750b50d50d50b5874c45855b34c44c450a5b64c44c54c450b5b35855b35855b650a5b650a4c14c15b84c4⟩,
⟨79,4,[w 111,w 68,w 37,w 80,w 58],hints 0x50a5855b650a4c15a44c94c14c151c4c74c15b35855b85855b650a5b850a4c54c15b85855b35855b350a5b650a5b650b4c14c44c4⟩,
⟨79,4,[w 235,w 68,w 37,w 80,w 58],hints 0x50a5855b350a4c158a4c94c14c150d50b4c14c45855b34c44c450a35d4c54c54c450b5b35855b35855b650a51c4c151c4c15b84c4⟩,
⟨79,4,[w 68,w 37,w 80,w 682,w 58],hints 0x5b35855b35855b35855b658550a50a4c158a4c94c15874c14c15874c150b4c74c15b35855b85854c44c45b65b835d4c150b4c150c⟩,
⟨79,4,[w 226,w 68,w 37,w 80,w 58],hints 0x50a5855b650a4c158a5874c14c150d4c74c14c458535b4c450a5b64c44c54c54c450c5b35855b650a5b650a5a44c15a44c15b84c4⟩,
⟨79,4,[w 68,w 37,w 80,w 58,w 852],hints 0x58558550a5b65b650a50a5b65b650a50b4c14c150b4c15874c94c14c150d4c74c14c44c45b35b835b5b650a5b850a4c150b4c150b⟩,
⟨79,4,[w 167,w 68,w 37,w 80,w 58],hints 0x5b35855b658550b5b358550b50d50b5b64c45855b84c44c45b85b84c451c4c44c450c5855b35855b350a50a4c14c14c45b84c45b8⟩,
⟨79,4,[w 153,w 68,w 37,w 80,w 58],hints 0x50a5855b350a4c158a4c94c150d50a4c14c45855b84c44c450a5b84c44c54c54c45895b35855b35855b650a50b4c15b84c45b84c4⟩,
⟨79,4,[w 162,w 68,w 37,w 80,w 58],hints 0x50a5b65b650a58a5875b350a5b650a5874c45b85b84c44c450a5b84c45a44c44c458958558550a5b650a5b64c14c14c45b84c45b8⟩,
⟨79,4,[w 149,w 68,w 37,w 80,w 58],hints 0x50a5855b650a58a5854c14c150d4c74c14c45855b84c44c450a5b84c44c54c54c450c5b35855b650a5b650a5874c15b84c45b84c4⟩,
⟨79,4,[w 68,w 37,w 251,w 80,w 58],hints 0x50a58535c5b35855b650a4c158a4c94c14c150d4c74c14c15c55c54c14c45855b84c44c450a5b84c44c45b85b84c44c54c54c450c⟩,
⟨79,4,[w 68,w 37,w 80,w 58,w 851],hints 0x58558550a50a5b35b635c4c150b50b4c14c15875874c14c150b50b4c14c45b85b84c44c45b85b84c44c45b85b84c44c54c54c450c⟩,
⟨79,5,[w 68,w 37,w 80,w 58],hints 0x35c50a5b350a35c5b65855850975b65b35b609650a58550a0954c15854c10945875b358a36e5875854c936e4c15b34c10934c150a4c109250b5b650d35650b50a4c73564c15b64c135b4c45b34c435b5b85855850915b85b35b80904c45854c435d4c45b64c435d5b850a50a08f5b85b65b808e4c450a4c408d5b84c14c508c4c450b4c53674c44c14c43675b850b50c⟩,
⟨80,4,[w 238,w 56,w 55,w 60,w 37],hints 0x3ff4b74bf3ff50d4b750a4b73ff5853ff50a4c54c54c45053ff5853ff4c44c450a3625184b75184b73ff5853ff58540840840a40a⟩,
⟨80,4,[w 56,w 55,w 850,w 60,w 37],hints 0x3ff4b74bf3ff4b757f4b757f3ff5853ff5854084b74b94083ff40840858550a40840a5054b740a3ff40a40a5854c440a40840a362⟩,
⟨80,4,[w 224,w 56,w 55,w 60,w 37],hints 0x58a4b75094b74084b74b940850a40840850a4c54c54c45074c458536340850a4084c459e4b759e4b73ff3ff40850a40850a40a40a⟩,
⟨80,4,[w 56,w 55,w 60,w 849,w 37],hints 0x4b75054b75053ff4b74bf3ff5853ff4084b74b940850a40840850a3ff40840850a40a5054b740a4c440a3ff40a36340840a40a50a⟩,
⟨80,4,[w 457,w 56,w 55,w 60,w 37],hints 0x3ff5055093ff40850d50a4083ff40840850a4c54c45053ff5853ff4c440850a4084c44b74b73ff5853ff58540850a40850a40a40a⟩,
⟨80,4,[w 111,w 56,w 55,w 60,w 37],hints 0x3ff4b74bf3ff4084b74b94083ff40840850a4c54b740a3ff40a40a58540840a40a50a5054b75853ff5853ff50a40850a4084c440a⟩,
⟨80,4,[w 56,w 229,w 55,w 60,w 37],hints 0x58a4b74bf4bf50d4b74b94b950a5853645c34b75c34b73ff3ff40840840a4c54c440a4c440a40a4c44c440a40a4c44c440a40a4c4⟩,
⟨80,4,[w 56,w 55,w 60,w 847,w 37],hints 0x5054b75054b73ff4b75093ff5853ff4084b750540850a4083ff40836440a4c54c440a4c440a40a4c43ff40a40a4c440840a40a4c4⟩
]
def nb5 : Array Node := #[
⟨80,4,[w 228,w 56,w 55,w 60,w 37],hints 0x3ff4b74bf3ff50d50a4b73ff5853ff50a40a4c54c440a3ff40a40a4c44c440a40a4c45054b73ff5853ff58540840840a4c440a4c4⟩,
⟨80,4,[w 167,w 56,w 55,w 60,w 37],hints 0x3ff5055093ff50d5054083ff40840858540a4c44c440a3ff40a40a4c440840a40a4c44b74b75853ff5853ff50a4084c440a4c440a⟩,
⟨80,4,[w 262,w 56,w 55,w 60,w 37],hints 0x58a5854b74084b74b940850a40840850a40a4c54c440a4c440a40a4c440840a40a4c457f4b73ff3ff40850a40850a40a4c440a4c4⟩,
⟨80,4,[w 162,w 56,w 55,w 60,w 37],hints 0x58a57f3ff40850a50a4083ff40840850a40a4c44c440a3ff40a40a4c440840a40a4c44b74b75853ff50a40850a4084c440a4c440a⟩,
⟨80,5,[w 56,w 55,w 60,w 37],hints 0xa43ff57f3ff0a35854b74b735958557f4bf3593ff4b73ff0a24085054080a150a4b74b734a50a5054b934a4084b740836450a3ff3ff3644085854080a04083ff40809f50a58550a09e40a4b740a09d4c45054c53694c44b74c436940a50540a3634c43ff3ff36340a58540a09c40a3ff40a09b4c45854c43624c440840836240a50a40a09a40a40840a0994c450a4c4⟩,
⟨81,4,[w 245,w 69,w 61,w 57,w 75],hints 0x4154b84c04155024b84fd4b84155764154fd4c54c54c34f34155764154c34c34fd35e5194b85194b8415576415576418418419419⟩,
⟨81,4,[w 69,w 61,w 825,w 57,w 75],hints 0x4154b84c04154b856e4b856e4155764155764184b84ba4184154184185764fd4184194f34b84194154194195764c341941841935e⟩,
⟨81,4,[w 97,w 69,w 61,w 57,w 75],hints 0x57d4b84fb4b84184b84ba4184fd4184184fd4c54c54c34f64c357635f4184fd4184c359f4b859f4b84154154184fd4184fd419419⟩,
⟨81,4,[w 69,w 61,w 57,w 844,w 75],hints 0x4b84f34b84f34154b84c04155764154184b84ba4184fd4184184fd4154184184fd4194f34b84194c341941541935f4184194194fd⟩,
⟨81,4,[w 909,w 69,w 61,w 57,w 75],hints 0x4154f34fb4154185024fd4184154184184fd4c54c34f34155764154c34184fd4184c34b84b84155764155764184fd4184fd419419⟩,
⟨81,4,[w 100,w 69,w 61,w 57,w 75],hints 0x4154b84c04154184b84ba4184154184184fd4c54b84194154194195764184194194fd4f34b85764155764154fd4184fd4184c3419⟩,
⟨81,4,[w 69,w 237,w 61,w 57,w 75],hints 0x57d4b84c04c05024b84ba4ba4fd5763615be4b85be4b84154154184184194c54c34194c34194194c34c34194194c34c34194194c3⟩,
⟨81,4,[w 69,w 61,w 57,w 601,w 75],hints 0x4f34b84f34b84154b84fb4155764154184b84f34184fd4184154183614194c54c34194c34194194c34154194194c34184194194c3⟩,
⟨81,4,[w 801,w 69,w 61,w 57,w 75],hints 0x4154b84c04155024fd4b84155764154fd4194c54c34194154194194c34c34194194c34f34b84155764155764184184194c34194c3⟩,
⟨81,4,[w 247,w 69,w 61,w 57,w 75],hints 0x4154f34fb4155024f34184154184185764194c34c34194154194194c34184194194c34b84b85764155764154fd4184c34194c3419⟩,
⟨81,4,[w 644,w 69,w 61,w 57,w 75],hints 0x57d5764b84184b84ba4184fd4184184fd4194c54c34194c34194194c34184194194c356e4b84154154184fd4184fd4194c34194c3⟩,
⟨81,4,[w 163,w 69,w 61,w 57,w 75],hints 0x57d56e4154184fd4fd4184154184184fd4194c34c34194154194194c34184194194c34b84b85764154fd4184fd4184c34194c3419⟩,
⟨81,5,[w 69,w 61,w 57,w 75],hints 0xb141556e4150b05764b84b836f57656e4c036f4154b84150af4184f34180ae4fd4b84b83684fd4f34ba3684184b84183614fd4154153614185764180ad4184154180ac4fd5764fd0ab4194b84190aa4c34f34c53654c34b84c33654194f341935f4c341541535f4195764190a94194154190a84c35764c335e4c341841835e4194fd4190a74194184190a64c34fd4c3⟩,
⟨82,3,[w 202,w 836,w 185,w 182],hints 0x3cb4e83d03cb3cc5014e83cc3d53cb3b43cb3dd4e74e83dd3d53cb3d53cb4f13dd⟩,
⟨82,3,[w 430,w 202,w 185,w 182],hints 0x3cb4e83d03cb4f04f14f14f33db3cb3b53cb3cc4e85013cc5013cb3b43cb3dd3dd⟩,
⟨82,4,[w 202,w 279,w 185,w 182],hints 0x3cb5be3cb5b34e64e65b35be3d03cb4e63cb3cc4f33cc5014e64e65014f34e83cc4e63cc5013e83e83cc3cb3cb3cc3e83b45013cb3cb3ef4e63ef4f14f34f14f14e64f13ef4f33ef4f13d43db3ef3cb3cb3ef3d43b34f13cb3cb4f10b44f13ef3cc3cc3ef0b33dd4f13cc3dd⟩,
⟨83,3,[w 187,w 735,w 186,w 189],hints 0x3b24b24ac3b23c84b24a23c83cb3cb3c84b454b4b254c4b24783b23bc3bc47a3c8⟩,
⟨83,3,[w 831,w 187,w 186,w 189],hints 0x3b24b24ac3b247a4b24a947a47c3b247a3b23c84b24a23c83cb3cb3c847854c3c8⟩,
⟨83,4,[w 277,w 187,w 186,w 189],hints 0x3b25903b25b34b24b25b35904ac3b24b23b247a54a47a5604b24b256054a4a747a4b247a56047647c47a3b23b247a4763bc5603b23bc3c855c3c84b44b24b24b455c4a23c84b23c84b43b23cb3c84763cb3c83b23c84b44764783c85603c80b747a47a0b656054c3c847a3c8⟩,
⟨84,3,[w 176,w 830,w 191,w 192],hints 0x3cb4f33d03cb3cc5025013cc4923cb3b43cb4944f34f74944923cb4943cb5603cc⟩,
⟨84,3,[w 430,w 176,w 191,w 192],hints 0x3cb4f33d03cb5614f35604f34953cb3be3cb3cc5025013cc5013cb3b43cb4943cc⟩,
⟨84,4,[w 265,w 176,w 191,w 192],hints 0x3cb5be3cb5b34f34f35b35be3d03cb4f33cb49b55c49b5604f34f356055c4f749b4f349b56049149549b3cb3cb49b4913bc5603cb3cb3cc4f33cc50155c5025014f35013cc55c3cc5014994993cc3cb3cb3cc4993b45013cb3cb3cc49b3cc0ba5605600b949b4943cc5603cc⟩,
⟨85,2,[w 433,w 435,w 63],hints 0x4b24644964643cb46454c3cb3cb4b24b43cb⟩,
⟨85,3,[w 433,w 87,w 63,w 88],hints 0x4644ac48e4644b24b24b10bc47c4644614643c84ac4b43c83c846454c3c83cb3cb⟩,
⟨85,2,[w 421,w 436,w 63],hints 0x3c846447a3c83cb46447a3cb3cb4b23c83cb⟩,
⟨85,3,[w 436,w 87,w 63,w 88],hints 0x4644ac48e4643cb0be3ce3cb3cb46447a3cb3c84b44ac3c83c846447a3c84b13cb⟩,
⟨85,3,[w 125,w 63,w 888,w 88],hints 0x3ca4b24b13ca4614ac4964614643ca3c84ac4b43c83cb3cb3ca4b13c84615433c8⟩
]
def nb6 : Array Node := #[
⟨85,3,[w 886,w 125,w 63,w 88],hints 0x4644ac47d4643c84ac4b43c83c84644623c83ca4b24b13ca4613ca3cb3cb3ca4b1⟩,
⟨85,3,[w 435,w 87,w 125,w 63],hints 0x3c84644623c83ca4644613ca3cb3cb3ca0bc4ac4644964644ac3c84b43c84b23ca⟩,
⟨85,3,[w 421,w 87,w 125,w 63],hints 0x3c84644623c847a46447a4643c80be3c84b247a46447a4643c84b43c84ac3ca3ca⟩,
⟨85,3,[w 87,w 63,w 764,w 88],hints 0x3c84ac4b43c84624ac48f4624643c83ca4b24b13ca3cb3cb3ca4b13ca4625433ca⟩,
⟨85,3,[w 438,w 87,w 63,w 88],hints 0x4644ac48e4643ca4b24b13ca3ca4644613ca3c84ac4b43c84623c83cb3cb3ca4b1⟩,
⟨85,3,[w 87,w 125,w 63,w 693],hints 0x4644643c84ac4b43c83c848e48f3c83ca4b24b13ca3ca47d4963ca3cb3cb3ca4b1⟩,
⟨85,3,[w 884,w 87,w 125,w 63],hints 0x3c84644623c83ca4644613ca3cb3cb3ca4b14654644ac3c84b43c84b23ca4b13ca⟩,
⟨85,4,[w 87,w 125,w 63,w 88],hints 0x4640c74645404ac4ac5400c64654644ac4643c83d03c84b44ac4ac4b43d04b43c84ac3c83c848b3c80c54644640c448b4623c84643c83ca4ac3ca4b10c34b24b14ac4b13ca0c23ca3ca47a3ca0c14644640c047a4613ca4643ca4b13c83cb3ca0bf3cb3ca3c83ca4b10bd4b1⟩,
⟨86,3,[w 822,w 193,w 194,w 195],hints 0x3994d056e3993a14de4db3a13a63a63a14db3a74d057b3a757639957b3a13a33a3⟩,
⟨86,3,[w 867,w 193,w 194,w 195],hints 0x57d4d04d74d73a14de4db3a14db3a13a14db3a74d057b3a73993993a33a33a14db⟩,
⟨86,4,[w 325,w 193,w 194,w 195],hints 0x39756e3975764ce4ce57656e4fb3974ce3973a14ce3a14d956e4de4d94ce4d93a156e3a14d93973a63a15763a63a13973a14d95764d93a74f33a757b4ce4ce57b4f34d03a74ce3a70ca5765763a73973973a75763990c939739957b4fd4fd3a73a13a13a74fd3a357b3a13a3⟩,
⟨87,2,[w 439,w 64,w 352],hints 0x3cb3d93d93cb3dd3f63dd3cc3d93cb3c63cb⟩,
⟨87,3,[w 94,w 439,w 64,w 109],hints 0x3cb4ee3cd3cb3cc3d05013cc3d93cb3c63cb3dd3d00cc3dd3d93cb3d93cb4f13dd⟩,
⟨87,2,[w 384,w 454,w 64],hints 0x4fd3cb3f23cb4fd3cb3c63cb3dd3f65013dd⟩,
⟨87,3,[w 384,w 94,w 64,w 109],hints 0x3cb4ee3cd3cb0ce3d03f63f63db3cb3c73cb3cc3d05013cc4fd3cb3c63cb3dd3dd⟩,
⟨87,3,[w 880,w 122,w 64,w 109],hints 0x3cb4fe3cd3cb3cc3d05013cc4fe3cb3c73cb3ef3d03e13ef3db3cb4f13cc3dd3dd⟩,
⟨87,3,[w 879,w 122,w 64,w 109],hints 0x3db4f03de3db3cc3d05013cc3ed3db3d93db3ef3e13d03ef3cb3cb3dd3dd3cc4f1⟩,
⟨87,3,[w 94,w 122,w 64,w 352],hints 0x3cb3d83d83cb3cc3d05013cc3ea3cb3c63cb3ef3ef3d83cb3d83cb3f63cc0cc3cc⟩,
⟨87,3,[w 454,w 94,w 122,w 64],hints 0x3ea3cb3c63cb3db3cb3c53cb0ce3cc3dd3dd4fd3cb3cd3cb3d03cc5013cc3e13ef⟩,
⟨87,3,[w 94,w 878,w 64,w 109],hints 0x3cb4ee3cd3cb3cc3d05013cc3ea3cb3ef3d03e13ef3db3cb3c73cb4f13cc3dd3dd⟩,
⟨87,3,[w 890,w 94,w 64,w 109],hints 0x3ea5003f33ea3ef3d03e13ef3ed3ef3ef4fe3cc5013d03cc3cb3cb3dd3dd4f13cc⟩,
⟨87,3,[w 94,w 122,w 876,w 64],hints 0x4ed3cb3ea3cb3c63cb3cc3d05013cc3db3cb3c53cb3ef3d03e13ef4f13cc3dd3dd⟩,
⟨87,3,[w 803,w 94,w 122,w 64],hints 0x5003cc3cc4ee4f03ef3ef4fe4f13cc3dd3dd3cb3cb3cc5013cc3d03ef3e13ef3d0⟩,
⟨87,4,[w 94,w 122,w 64,w 109],hints 0x3cb3d03cb4ed0d74ed4ed3d03cd3cb0d63cb3cc4fb3cc5013d03d05014fb5013cc3d03cc0d53ea3ea3cc3cb3cb3cc3ea3c60d43cb3cb3ef0d33ef4f13d03d04f10d23e13ef3d03ef0d13d83db3ef3cb3cb3ef3d83c50d03cb3cb4f10cf4f13ef3cc3cc3ef0cd3dd4f13cc3dd⟩,
⟨88,3,[w 873,w 142,w 146,w 197],hints 0x3c94ad4c73c93ca4b24b23ca3c93ca3ca4b23a64ad3ac3a63a43a63a63ca4df3a6⟩,
⟨88,3,[w 438,w 142,w 146,w 197],hints 0x3a44ad3aa3a43ca4b24b23ca3da3a43a53a53a64ad4de3a63c93a63a64b23ca3a6⟩,
⟨88,3,[w 200,w 868,w 142,w 146],hints 0x3c83a43a53a54ac3a44b43a44b13ca3a43a63a63c93a63ca4f13a63a64ac4ad3a6⟩,
⟨88,3,[w 549,w 200,w 142,w 146],hints 0x3c83a43c83a43a43a63a63c93a64b14b23a63c83a43c83a43ca3ca4ad3a64c03a6⟩,
⟨88,4,[w 200,w 142,w 146,w 197],hints 0x3a43d03a44dc4ac4ac4dc3d03ab3a44ac3a43ca4ac3ca4b10dc4b14b14ac4b13ca0db3ca4b13c83c83ca3a43a43ca3c83a54b13a43a53a64c03a64de4ac4ac4de4c04ad3a64ac3a60da3a43a43a63c83a63a63a43a60d93c83c93a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨89,3,[w 871,w 207,w 216,w 196],hints 0x3ef3c43c93c93cb3cb3ca3eb3ca3ec4c13ca4c03c43cd3c44c13ec4c13ec4c43ca⟩,
⟨89,3,[w 869,w 207,w 216,w 196],hints 0x3ef3c43c93c93c43ea3c43ea4c53ec4c43ec3c43ea3c43ea41d3ec4c03ec3ca3ca⟩,
⟨89,4,[w 207,w 216,w 196,w 303],hints 0x3c43d03c450a4c04c050a3d03cd3c44c03c43ec4c03ec4c13d04c14c14c04c13ec3d03ec4c13ea3ef3ec3c43c43ec3ea3c94c13c43c93ca4c03ca4c40df4c44c44c04c43ca0de3ca4c43c43cb3ca3ea3cb3ca3c43ca4c43ea3eb3ca4c13ca4c43ec3ec4c44c14c43ca3ec3ca⟩
]
def nb7 : Array Node := #[
⟨90,5,[w 4,w 17,w 24,w 178,w 15,w 288],hints 0x4f340a40a4b140a7284a04b14b14f540a3ff40a45a3ff4a04ac3ff4583ff45f40a46140a45f4a04a745f54045f45f4b14763ff40540540a40840a32c4084a04a44084fd4084084b13ff40840847940845f463408⟩,
⟨90,5,[w 18,w 4,w 17,w 178,w 15,w 129],hints 0x4a03ff3ff4583ff7354ac5764ac4fb4763ff40540545f4ac54045f54045f45f5403ff4084084794084ac4fd4084fd4084084fd40845f4634083ff40a40a45a40a4ab4ac40a4b140a40a45f46140a40840a40a4fd⟩,
⟨90,5,[w 98,w 18,w 4,w 17,w 178,w 15],hints 0x4a04f34a04f345f4a04a745f54045f45f5404084a04a44084fd4084084fd40845f46340840a4f34a040a4b140a40a45f46140a40840a40a4fd4ac3ff4583ff3ff4764054054083ff40847940a3ff40a45a⟩,
⟨90,4,[w 18,w 4,w 24,w 866,w 15],hints 0x45f4a04a745f3ff4a74fb3ff3ff4644054054084a74aa40840845f4634083ff40840845d40a4a64a740a40a45f46140a3ff40a40a45a40840a40a4fd⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 864,w 15],hints 0x4a04a03ff4f34fb3ff3ff5767353ff45f4f34f745f45f3770e445f4643ff4054054085024fd40840832c3574083ff40840845d40845f46340840a4f34f540a40a4b172840a3ff40a40a45a40a45f46140a40840a40a4fd⟩,
⟨90,5,[w 947,w 18,w 4,w 17,w 24,w 15],hints 0x3ff4f35763ff45f4f34f745f4763ff4054054085024fd4083ff40840847940845f46340840a4b24b140a3ff40a40a45a40a45f46140a40840a40a4b14a04a03ff4583ff57645f54045f5404084fd4084fd40a4b140a4b1⟩,
⟨90,5,[w 863,w 18,w 4,w 17,w 24,w 15],hints 0x3ff4a04ac3ff45f4a04a745f4643ff4054054084a04a44083ff40840845d40845f46340840a4b24a040a3ff40a40a45a40a45f46140a40840a40a4fd4f34a05763ff54045f54045f4fd4084fd4084b140a⟩,
⟨90,6,[w 18,w 4,w 17,w 24,w 178,w 15],hints 0xe74a04a00e64f34f33334a04a00e54f34f33ff56e3ff0e34a04a00e256e4ac3ff4a03ff32c6494583ff3773ff45f53b45f5404a04a054053b4a745f4a045f54061554045f37745f45f61545f54037754054047647645f3ff3ff45f4764055403ff4054084f34084fd4a04a04fd4f34a44084a04084fd32c4fd40832c40840832c4084fd32c4fd4fd3ff3ff4084764084083ff4084fd47647940849b40861545f45f61549b46340845f40840a4a040a32c4f34f30e14a04a040a4f340a33067b4b140a37740a3303ff3ff40a32c40a32c32c45a40a47a40a61545f45f61547a46140a45f40a32c40840840a4fd40a40a40840a32c4fd4fd⟩,
⟨90,4,[w 18,w 256,w 17,w 15,w 129],hints 0x4a03ff45d3ff4054054634ac5404633ff4084084794084ac4fd40840847a4634083ff40a40a45e40a4b14b140a40a46347a40a40840a40a4b1⟩,
⟨90,4,[w 98,w 18,w 256,w 17,w 15],hints 0x4634a04a74634084a04a440840847a46340840a4b24b140a40a46347a40a40840a40a4b14ac3ff3ff45d4054054083ff40847940a3ff40a45e⟩,
⟨90,5,[w 18,w 256,w 17,w 24,w 15],hints 0x3ff5733ff0ea4a04a00e95734ac3ff4a03ff46353b4635404a04a054053b4a74634a046354045d45d4633ff3ff46345d4055403ff4054084f34084fd4a04a04fd4f34a44084a04084fd3ff3ff4084764084083ff4084fd47647940846340873147a47a73146346340847a40840a4a040a4b14f34b24b14a04b140a4f340a4b13ff3ff40a45d40a40a3ff40a4b145d45e40a47a40a73146346373147a47a40a46340a4b140840840a4fd40a40a40840a4b14fd4b1⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 15,w 862],hints 0x4a04a03ff4585763ff3ff5764fb3ff47a45f45f47a45f54054045f4763ff4054054084fd4fd4084084fd4fd4083ff40840847940845f4634087d74b140a40a58f4b14b156e3ff3fd3ff4b147a45f47a45f4084fd4084b1⟩,
⟨90,5,[w 18,w 804,w 4,w 17,w 24,w 15],hints 0x3ff57d56e3ff45f54054045f4643ff4054054084fd4fd4083ff40840845d40845f4634084a04a07883ff5763ff54045f54045f4fd4084fd40840a4b14b140a3ff40a40a45a40a45f46140a40840a40a4b140a4b14b140a⟩,
⟨90,5,[w 173,w 441,w 4,w 17,w 24,w 15],hints 0x3ff4b24ac3ff45f4b24a745f47c3ff4054054084b24a440840b40b40847940845f4634084f54b24b13ff5963ff4b145f54045f4b14084fd40840a4b258f40a45a40a40a46145f40a32c40a40a40840a4b17d740a⟩,
⟨90,5,[w 173,w 18,w 4,w 17,w 15,w 129],hints 0x4a03ff4763ff40540545f4ac54045f3ff4084084794084ac4fd40840845f4634083ff3fd3ff32c4ac4b14b156e47a45f47a45f4084fd4084b14583ff56e4ac4fb4ac45f47a45f47a5764080e940840a40a⟩,
⟨90,5,[w 98,w 173,w 18,w 4,w 17,w 15],hints 0x45f4a04a745f4084a04a440840845f4634084b24b24b14f547a45f47a45f4084fd4084b157d4a05764a045f47a45f47a5764080ea40840a40a4ac3ff3ff4764054054083ff4084793fd3ff3ff4b13ff4587883ff⟩,
⟨90,6,[w 173,w 18,w 4,w 17,w 24,w 15],hints 0x3ff56e3ff0f04a04a00ef56e4ac3ff4a03ff45f53b45f5404a04a054053b4a745f4a045f54047647645f3ff3ff45f4764055403ff4054084f34084fd4a04a04fd4f34a44084a04084fd3ff3ff4084764084083ff4084fd47647940849b40867b45f45f67b49b46340845f4080ee4a04b24b14f34b24b14a04b132c4f34f532c32c3fd3303ff3ff4b132c4b14b147a47a67b45f45f67b47a47a4b145f45f4b140840832c4fd4fd32c4084084b14fd4b10ed56e56e3304a04a00ec56e56e3304a04a05ce32c4583773ff3ff37745f45f67b47a47a67b45f45f37747a47a32c32c32c32c40840832c3300eb32c40840861533040a3774b140a⟩,
⟨90,5,[w 487,w 18,w 17,w 24,w 15],hints 0x3ff5903ff5764a04a05765904ac3ff4a03ff46354a4635404a04a054054a4a74634a046354045d4644633ff3ff46345d4055403ff40540a4a040a4b15024b14b14a04b140a50240a4b13ff40b40a45d40b40a3ff40a4b145d45e40a47a40a7d94634637d947a47a40a46340a4084a04084fd5024a44fd4a04a04085024084fd4764794083ff4084084764084fd3ff3ff40847a4087d94634637d947a47a4084634084fd4b14b140840a40a4084b14084fd40a40a⟩,
⟨90,5,[w 18,w 4,w 17,w 670,w 24,w 15],hints 0x4584a04fb45856e4a05904a03ff3ff45f4a04a745f46446445f54045f47a47a45f4084a04a440849940840845d4fd4084084fd40845f4634084b24b24b14f54b145845a45a40a40a7284b147a45f47a45f4084fd4084b1⟩,
⟨90,5,[w 563,w 18,w 4,w 17,w 24,w 15],hints 0x4584a056e45845f4a04a745f46446445f5404084a04a440849940840845d40845f46340840a4b14b140a3fd40a40a45840a45f46140a40840a40a4b14a04f34a056e3ff3ff54045f54045f4fd4084fd4084b140a4b140a⟩,
⟨90,6,[w 18,w 4,w 17,w 24,w 15,w 288],hints 0x32c64f4f34a03774a04580f44583ff3303ff3ff3333ff4580f34583ff5903ff5764a04a05765904ac3ff4a03ff45f61b45f47a37747a47a61b47a45f37745f45f54a45f5404a04a054054a4a745f4a045f54045846445f3ff3ff45f4584055403ff40535232c0f240832c40840832c40832c32c32c4085104084fd4a04a04fd5104a44084a04084fd3ff3ff4084584084083ff4084fd45845d40849b40861b45f45f61b49b46340845f40835268740a4b137740a3524a04a04b132c4b132c32c4f54b13ff3ff32c4584580e13ff3ff4b14584584b147a47a61b45f45f61b47a47a4b145f45f4b140840832c4fd4fd32c4084084b14fd4b1⟩,
⟨90,4,[w 569,w 18,w 4,w 24,w 15],hints 0x4644a74fb4644084a74aa40849c40840846440a4b24a740a47c40a40a46440840a40a4fd45f4a754045f40540545f46440846340845f40a46140a45f⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 578,w 15],hints 0x4f34a056e4a056e4a04fb4a03ff3ff45f4a04a745f0f645f45f37754045f45f5404084a04a440836d40840832c4fd4084084fd40845f46340840a4b24a040a7d740a40a4b159640a40a57640a45f46140a40840a40a4fd⟩,
⟨90,5,[w 546,w 18,w 4,w 17,w 24,w 15],hints 0x57d4a05764a045f4a04a745f54045f45f5404084a04a44084fd4084084fd40845f46340840a4b24b140a4b140a40a4b140a45f46140a40840a40a4b15904a056e4a03ff3ff45f54045f5404084fd4084fd40a4b140a4b1⟩,
⟨90,6,[w 441,w 18,w 4,w 17,w 24,w 15],hints 0x3ff5903ff5764a04a05765904ac3ff4a03ff45f54a45f5404a04a054054a4a745f4a045f54045846445f3ff3ff45f4584055403ff4054085104084fd4a04a04fd5104a44084a04084fd3ff3ff4084584084083ff4084fd45845d40849b40868745f45f68749b46340845f40832c32c4b23524a04a040a32c40a0ee3ff3ff40a45840a40a3ff40a32c45845a40a47a40a68745f45f68747a46140a45f40a32c40840840a4fd40a40a40840a32c4fd4fd5d632c4f33774a04a00f85765760e73ff3ff0f75765763303ff3ff37754054068745f45f68754054037745f45f32c4fd4fd32c40840832c4fd4fd32c40840861b3524b137740a40a⟩,
⟨90,5,[w 18,w 17,w 24,w 215,w 15,w 440],hints 0x4a04084084fd40872e4f34fd4a44a44083ff40845d3ff4f34fb3ff4583ff45f40846340845f4f34f745f54045f45f4fd4993ff40540540840a40a32c40a4b14b140a4b140a40a4b13ff40a40a49a40a45f46140a⟩,
⟨90,5,[w 18,w 4,w 17,w 215,w 15,w 129],hints 0x4a03ff3ff4583ff7374fb5764ac4ac4993ff40540545f4fb54045f54045f45f5403ff40840845d4084f94fb4084fd40840845f4634083ff40a40a49a40a4b14b140a4b140a40a4b140a45f46140a40840a40a4b1⟩,
⟨90,5,[w 98,w 18,w 4,w 17,w 215,w 15],hints 0x4f34a04f34a045f4a04a745f54045f45f5404084a04f34084fd40840845f46340840a4b24b140a4b140a40a4b140a45f46140a40840a40a4b14fb3ff4583ff3ff4994054054083ff40845d40a3ff40a49a⟩,
⟨90,4,[w 18,w 4,w 24,w 503,w 15],hints 0x45f4a04a745f3ff4a04ac3ff3ff4644054054084a04a440840845f4634083ff40840845d40a4b24b140a40a45f46140a3ff40a40a45a40840a40a4b1⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 556,w 15],hints 0x4f34a03ff4a04ac3ff3ff5767373ff45f4a04a745f45f3770fd45f4643ff4054054084a04a44084084fd72e4083ff40840845d40845f46340840a4b24b140a40a32c33240a3ff40a40a45a40a45f46140a40840a40a4b1⟩,
⟨90,5,[w 555,w 18,w 4,w 17,w 24,w 15],hints 0x3ff4a05763ff45f4a04a745f4993ff4054054084a04fd4083ff40840845d40845f46340840a4b24b140a3ff40a40a49a40a45f46140a40840a40a4b14f34a03ff4583ff57645f54045f5404084fd4084fd40a4b140a4b1⟩,
⟨90,5,[w 552,w 18,w 4,w 17,w 24,w 15],hints 0x3ff4f34fb3ff45f4f34f745f4643ff4054054085024f34083ff40840845d40845f46340840a4b14b140a3ff40a40a45a40a45f46140a40840a40a4b14a04a05763ff54045f54045f4fd4084b140a4b140a⟩
]
def nb8 : Array Node := #[
⟨90,6,[w 18,w 4,w 17,w 24,w 215,w 15],hints 0x1004f34f30ff4a04a03334f34f30fe4a04a03ff56e3ff0fc4a04a00fb56e4fb3ff4a03ff32c64c4583ff3773ff45f53b45f5404a04a054053b4a745f4a045f54061854045f37745f45f61845f54037754054049949945f3ff3ff45f4994055403ff4054084f340832c4a04a00fa4f34f34084a04083456824fd4083774083453ff3ff40832c40832c32c45d40849b40861845f45f61849b46340845f40840a4a040a4b14f34b24b14a04b140a4f340a4b132c4b140a32c40a40a32c40a4b132c4b14b13ff3ff40a49940a40a3ff40a4b149949a40a47a40a61845f45f61847a46140a45f40a4b140840840a32c40a40a40840a4b132c4b1⟩,
⟨90,4,[w 258,w 4,w 17,w 15,w 129],hints 0x4a03ff45a3ff4054054614ac5404613ff40840845e4084ac4fd40840846149b4083ff40a40a49a40a4b14b140a40a49b46140a40840a40a4b1⟩,
⟨90,4,[w 98,w 258,w 4,w 17,w 15],hints 0x4614a04a74614084a04a440840846149b40840a4b24b140a40a49b46140a40840a40a4b14ac3ff3ff45a4054054083ff40845e40a3ff40a49a⟩,
⟨90,5,[w 258,w 4,w 17,w 24,w 15],hints 0x3ff5703ff1034a04a01025704ac3ff4a03ff46153b4615404a04a054053b4a74614a046154045a45a4613ff3ff46145a4055403ff4054084f34084fd4a04a04fd4f34a44084a04084fd3ff3ff40845a4084083ff4084fd45a45e40849b40872b46146172b49b49b40846140840a4a040a4b14f34b24b14a04b140a4f340a4b13ff3ff40a49940a40a3ff40a4b149949a40a46140a72b49b49b72b46146140a49b40a4b140840840a4fd40a40a40840a4b14fd4b1⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 15,w 547],hints 0x4a04a03ff4585763ff3ff5764ac3ff49b45f45f49b45f54054045f4993ff4054057db4fd4084085bc4fd4fd56e3ff3f73ff4fd49b45f49b45f40a4b14b140a40a4b14b140a3ff40a40a49a40a45f46140a4b140a40a4b1⟩,
⟨90,5,[w 18,w 4,w 531,w 17,w 24,w 15],hints 0x3ff57d56e3ff45f54054045f4643ff4054054a04a078a3ff5763ff54045f54045f4084fd4fd4083ff40840845d40845f4634084084fd4fd40840a4b14b140a3ff40a40a45a40a45f46140a40a4b14b140a40840a40a4b1⟩,
⟨90,5,[w 154,w 208,w 18,w 17,w 24,w 15],hints 0x3ff5024fb3ff45f5024f745f49c3ff40540540a4b14b140a40b40b40a49a40a45f46140a4a44a44fd3ff5bf3ff4fd45f54045f4b140a4b140a4085025bc40845d40840846345f40832c40a40840a4084fd7db408⟩,
⟨90,5,[w 154,w 18,w 4,w 17,w 15,w 129],hints 0x4a03ff4993ff40540545f4fb54045f3ff3f73ff32c4fb4fd4fd56e49b45f49b45f3ff40a40a49a40a4b14b140a40a45f46140a4b140a40a4b14583ff56e4fb4ac4ac45f49b45f49b40840857640a10240a⟩,
⟨90,5,[w 98,w 154,w 18,w 4,w 17,w 15],hints 0x45f4a04a745f5024a04a44a449b45f49b45f40a4b24b140a40a45f46140a4b140a40a4b157d4a05764a045f49b45f49b40840857640a10340a4fb3ff3ff4994054053f73ff3ff4fd40a3ff40a49a3ff45878a3ff⟩,
⟨90,6,[w 154,w 18,w 4,w 17,w 24,w 15],hints 0x3ff56e3ff1094a04a010856e4fb3ff4a03ff45f53b45f5404a04a054053b4a745f4a045f54049949945f3ff3ff45f4994055403ff4051074f35024fd4a04a04fd4f34a432c4a04a432c32c3f73453ff3ff4fd32c4fd4fd49b49b68245f45f68249b49b4fd45f45f40a4a040a4b14f34b24b14a04b140a4f340a4b13ff3ff40a49940a40a3ff40a4b149949a40a47a40a68245f45f68247a46140a45f40a4b132c4b140a4fd40a40a32c40a4b14fd4b110656e56e33f4a04a010556e56e3334a04a05d332c4583773ff3ff37745f45f68249b49b68245f45f37749b49b6183454083774fd40832c32c32c32c40a40a32c34510432c40a40a⟩,
⟨90,5,[w 541,w 4,w 17,w 24,w 15],hints 0x3ff5903ff5764b24b25765904ac3ff4b23ff46154a4615404b24b254054a4a74614b246154045a4644613ff3ff46145a4055403ff4054084f34084fd4b24b24fd4f34a44084b24084fd3ff40b40845a40b4083ff4084fd45a45e40849b4087d54614617d549b49b40846140840a4f340a4b14b24b24b14f34b140a4b240a4b149949a40a3ff40a40a49940a4b13ff3ff40a49b40a7d54614617d549b49b40a46140a4b14fd4b140a40840a40a4fd40a4b1408408⟩,
⟨90,5,[w 18,w 4,w 17,w 534,w 24,w 15],hints 0x4584a04ac45856e4a05be4a03ff3ff45f4a04a745f46446445f54045f49b49b45f5024a04a44a44fd45845d45d40840872e4fd49b45f49b45f40a4b24b140a47640a40a45a4b140a40a4b140a45f46140a4b140a40a4b1⟩,
⟨90,5,[w 758,w 18,w 4,w 17,w 24,w 15],hints 0x4584f356e45845f4f34f745f46446445f5404084fd4a44083f740840845840845f46340840a4b14b140a47640a40a45a40a45f46140a40840a40a4b14a04a04f356e3ff3ff54045f54045f4fd4084fd4084b140a4b140a⟩,
⟨90,6,[w 18,w 4,w 17,w 24,w 15,w 440],hints 0x32c6534a04f33774a045810d4583ff33f3ff3ff3333ff45810c4583ff5be3ff5764f34f35765be4fb3ff4f33ff45f62245f49b37749b49b62249b45f37745f45f56345f5404f34f35405634f745f4f345f54045846445f3ff3ff45f4584055403ff40533f68c4084fd37740833f4f34f34fd32c4fd32c32c4a44fd3ff3ff32c4584580fa3ff3ff4fd4584584fd49b49b62245f45f62249b49b4fd45f45f33f32c10b40a32c40a40a32c40a32c32c32c40a51040a4b14f34b14b15104b140a4f340a4b13ff3ff40a45840a40a3ff40a4b145845a40a47a40a62245f45f62247a46140a45f40a4b132c4b140a4fd40a40a32c40a4b14fd4b1⟩,
⟨90,4,[w 539,w 18,w 4,w 24,w 15],hints 0x4644f74ac4644085024f740849c40840846440a4b14b140a47c40a40a46440840a40a4b145f4a754045f40540545f46440846340845f40a46140a45f⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 537,w 15],hints 0x4a04a056e4f356e4f34ac4ac3ff3ff45f4f34f745f10f45f45f37754045f45f5404085024f34087db4084084fd5bf40840857640845f46340840a4b14b140a37540a40a32c4b140a40a4b140a45f46140a40840a40a4b1⟩,
⟨90,5,[w 18,w 535,w 4,w 17,w 24,w 15],hints 0x57d4a05764a045f4a04a745f54045f45f5404084a04a44084fd4084084fd40845f4634085be4a056e4a03ff3ff45f54045f5404084fd4084fd40a4b24b140a4b140a40a4b140a45f46140a40840a40a4b14b140a40a4b1⟩,
⟨90,6,[w 208,w 18,w 4,w 17,w 24,w 15],hints 0x3ff5be3ff5764f34f35765be4fb3ff4f33ff45f56345f5404f34f35405634f745f4f345f54045846445f3ff3ff45f4584055403ff40532c32c50233f4f34f340832c4081073ff3ff4084584084083ff40832c45845d40849b40868c45f45f68c49b46340845f40840a51040a4b14f34b14b15104b140a4f340a4b13ff3ff40a45840a40a3ff40a4b145845a40a47a40a68c45f45f68c47a46140a45f40a4b140840840a32c40a40a40840a4b132c4b15da32c4a03774f34a01115765761003ff3ff1105765763333ff3ff37754054068c45f45f68c54054037745f45f62233f4fd37740840832c4b14b132c40a40a32c4b14b132c40a40a⟩,
⟨90,5,[w 4,w 17,w 24,w 432,w 15],hints 0x40a4a040a4b14f34b24b14a04b140a4f340a3ff5703ff3334a04a03335704ac3ff4a03ff45840a40a3ff4b13ff3ff40a40a4584b145a45f53b45f5404a04a054053b4a745f4a045f45f72845f47a40a40a47a72846145f40a40a54045846445f3ff3ff45f4584055403ff4054084f34084fd4a04a04fd4f34a44084a04084fd40a40a4084b140840840a40a4fd4b14b14fd3ff3ff4084584084083ff4084fd45845d40849b40872845f45f72849b46340845f408⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 432,w 15],hints 0x4a04f34a04f33ff4a04ac3ff4583ff3ff45845f4a04a745f45f47a47a45f4643ff4054054084a04a44084fd4084084fd3ff40840845d40845f4634084a04f34a04f340a40a3ff4583ff45847a45f47a45f4084fd4084fd⟩,
⟨90,5,[w 18,w 17,w 24,w 344,w 15],hints 0x4084f34084fd4a04a04fd4f34a44084a04083ff5733ff3334a04a03335734ac3ff4a03ff4584084083ff4fd3ff3ff4084084584fd45d45f53b45f5404a04a054053b4a745f4a045f45f72e45f49b40840849b72e46345f40840854045846445f3ff3ff45f4584055403ff40540a4a040a4b14f34b24b14a04b140a4f340a4b140840840a4fd40a40a40840a4b14fd4b14b13ff3ff40a45840a40a3ff40a4b145845a40a47a40a72e45f45f72e47a46140a45f40a⟩,
⟨90,5,[w 18,w 4,w 17,w 24,w 344,w 15],hints 0x4f34a04f34a03ff4a04ac3ff4583ff3ff45845f4a04a745f45f49b49b45f4643ff4054054f34a04f34a04084083ff4583ff45849b45f49b45f40a4b24b140a4b140a40a4b13ff40a40a45a40a45f46140a4b140a40a4b1⟩,
⟨90,5,[w 18,w 4,w 24,w 917,w 15],hints 0x45f53b45f5404a04a054053b4a745f4a045f3ff3333ff3334a04a03333334ac3ff4a03ff3ff45f3ff45854046445845f4053ff5404054084f34084fd4a04a04fd4f34a44084a040840849b40833345f45f33349b46340845f4084fd3ff3ff4084584084083ff4084fd45845d40a4a040a4b14f34b24b14a04b140a4f340a40a47a40a33345f45f33347a46140a45f40a4b13ff3ff40a45840a40a3ff40a4b145845a4b140840840a4fd40a40a40840a4b14fd4b1⟩,
⟨90,6,[w 18,w 4,w 17,w 577,w 24,w 15],hints 0x3ff3333ff3334a04a03333334ac69733356e3774a04a065f3335763773ff3ff45f53b45f5404a04a054053b4a745f4a045f54045846445f3ff3ff45f4584055403ff40545f5e245f5e23773773335e211745f37745f4084f34084fd4a04a04fd4f34a44084a04084fd3ff3ff4084584084083ff4084fd45845d40833340833332c32c33311611540832c40840849b4085e245f45f5e249b46340845f40840a4a040a4b14f34b24b14a04b140a4f340a4b13ff3ff40a45840a40a3ff40a4b145845a40a33040a33332c32c33311411340a32c40a40a47a40a5e245f45f5e247a46140a45f40a4b140840840a4fd40a40a40840a4b14fd4b1⟩,
⟨90,5,[w 429,w 4,w 17,w 24,w 15],hints 0x3ff56e3ff5764b24b257656e4ac3ff4b23ff45f54a45f5404b24b254054a4a745f4b245f54047647c45f3ff3ff45f4764055403ff4054085104084fd4b24b24fd5104a44084b24084fd3ff40b40847640b4083ff4084fd47647940849b4087d745f45f7d749b46340845f40840a56e40a4b14b24b24b156e4b140a4b240a4b157645a40a3ff40a40a57640a4b13ff3ff40a45f40a7d747a4617d745f45f40a47a40a4b14fd4b140a40840a40a4fd40a4b1408408⟩,
⟨90,5,[w 429,w 18,w 4,w 17,w 24,w 15],hints 0x3ff4a04ac3ff45f4a04a745f4763ff4054054084a04a44083ff40840847940845f4634084b24b24a056e3ff3fd3ff57647a45f47a45f4084fd4084fd4f34a056e4a04583ff5763ff45f47a45f47a4fd4084fd40840a40a⟩,
⟨90,5,[w 272,w 18,w 17,w 24,w 15],hints 0x3ff56e3ff57650250257656e4ac3ff5023ff45f56345f5405025025405634f745f50245f54049949c45f3ff3ff45f4994055403ff40540a51040a4b15024b14b15104b140a50240a4b13ff40b40a49940b40a3ff40a4b149949a40a47a40a7db45f45f7db47a46140a45f40a40856e4084fd5024a44fd56e4fd4085024084fd57645d4083ff4084085764084fd3ff3ff40845f4087db49b4637db45f45f40849b4084fd4b14b140840a40a4084b14084fd40a40a⟩,
⟨90,5,[w 272,w 18,w 4,w 17,w 24,w 15],hints 0x3ff4f34ac3ff45f4f34f745f4993ff4054055025024f356e3ff3f73ff57649b45f49b45f40a4b14b140a3ff40a40a49a40a45f46140a4b140a40a4b14a04a056e4f34583ff5763ff45f49b45f49b4084084b140a4b140a⟩,
⟨90,5,[w 789,w 18,w 4,w 24,w 15],hints 0x46456e46457654454457656e4ac4645444644085634084fd5444fd4fd5634fd4085444084fd49949c4084644084084994084fd46446440a54a40a4b15444b14b154a4b140a54440a4b147647c40a46440a40a47640a4b14644644b140840840a4fd40a40a40840a4b14fd4b145f56e45f5405444a754056e54045f54445f54057640545f46440545f57645f54046446445f40840849b33346349b40840845f33345f45f40a40a47a33346147a40a40a45f33345f⟩,
⟨90,6,[w 18,w 4,w 17,w 24,w 15,w 129],hints 0x33365f4a056e3774a03336973ff5763773ff33356e56e5763335763333334ac33362a11d45f37745f45f62a45f62a37737745f62a45f54056e54054062a54045f56e45f54062a54045f57645f45f62a45f54057654033311c11b40832c40840833340833332c32c4085be4084fd56e4fd4fd5be4fd40856e4084fd1084fd4085764084080fb4084fd5764fd40849b40862a45f45f62a49b46340845f40833311a11940a32c40a40a33340a33332c32c40a59040a4b156e4b14b15904b140a56e40a4b10ef4b140a57640a40a0e240a4b15764b140a47a40a62a45f45f62a47a46140a45f40a4b140840840a4fd40a40a40840a4b14fd4b1⟩,
⟨90,5,[w 18,w 744,w 4,w 17,w 24,w 15],hints 0x3ff4a04ac3ff45f4a04a745f4763ff4054054084a04a44083ff40840847940845f4634084a04f34a04f33ff4583ff57645f54045f5404084fd4084fd40a4f34a040a3ff40a40a45a40a45f46140a40840a40a4fd4b140a⟩,
⟨90,5,[w 18,w 4,w 570,w 17,w 24,w 15],hints 0x3ff4a04fb3ff45f4a04a745f4993ff4054054f34a04f34a03ff4583ff57645f54045f5404084a04f34083ff40840845d40845f4634084fd40840a4b24b140a3ff40a40a49a40a45f46140a4b140a40a4b140840a40a4b1⟩
]
def nb9 : Array Node := #[
⟨90,5,[w 98,w 248,w 18,w 4,w 17,w 24],hints 0x54045f45f5404fd4084084fd40845f4634084b140a40a4b140a45f46140a40840a40a4b15764a04a045f4a745f4a04084a44084b240a4b140a3ff3ff45f54045f5404084fd4084fd40a4b140a4b13334a0⟩,
⟨90,5,[w 98,w 248,w 18,w 4,w 17,w 15],hints 0x45f54054045f4084fd4fd40840845f46340840a4b14b140a40a45f46140a40840a40a4b14a04a054045f54045f4fd4084fd4084b140a4b140a56e3ff3ff4644054054083ff40845d40a3ff40a45a3333ff⟩,
⟨90,6,[w 98,w 18,w 4,w 17,w 24,w 15],hints 0x12212157d5763335763334a04a045f53b45f5404a04a054053b4a745f4a045f54065f54045f57645f45f65f45f5405765404084f34084fd4a04a04fd4f34a44084a04084fd1094fd4085764084080fc4084fd5764fd40849b40865f45f45f65f49b46340845f40840a4a040a4b14f34b24b14a04b140a4f340a4b10f04b140a57640a40a0e340a4b15764b140a47a40a65f45f45f65f47a46140a45f40a4b140840840a4fd40a40a40840a4b14fd4b162a33356e3774a04a05e23333ff3775763ff37745f45f65f54054065f45f45f37754054032c40840833f4fd4fd12040840832c4fd4fd32c40a40a3304b14b111f40a40a32c4b14b1⟩,
⟨90,4,[w 955,w 18,w 17,w 24,w 15],hints 0x3ff4a04ac3ff4634a04a74634643ff40540540a4b14b140a40b40b40a45e40a46347a40a4084a44a04084794084083ff40846347a4084b140a40840a⟩,
⟨90,5,[w 18,w 565,w 4,w 17,w 24,w 15],hints 0x3ff4a04ac3ff45f4a04a745f4643ff4054054084a04a44083ff40840845d40845f4634084a04f34a056e3ff4583ff45847a45f47a45f40812440832c4a04b14b14f53ff4583ff45847a45f47a45f4084fd4084b140a40a⟩,
⟨90,4,[w 561,w 4,w 17,w 24,w 15],hints 0x3ff4b24ac3ff4614b24a74614643ff4054054084b24a440840b40b40845e40846149b40840a4b24b140a49a40a40a3ff40a46149b40a4b140a40a408⟩,
⟨90,5,[w 18,w 4,w 560,w 17,w 24,w 15],hints 0x3ff4f34fb3ff45f4f34f745f4643ff4054054a04a04f356e3ff4583ff45849b45f49b45f4f34fd4a44a43ff4583ff45849b45f49b45f40840840a4b14b140a3ff40a40a45a40a45f46140a12640a40a32c4b140a40a4b1⟩,
⟨90,6,[w 248,w 18,w 4,w 17,w 24,w 15],hints 0x12212157d33356e56e3ff3333ff45f69745f54056e54054069754045f56e45f54045846445f3ff3ff45f4584055403ff4054085be4084fd56e4fd4fd5be4fd40856e4084fd3ff3ff4084584084083ff4084fd45845d40849b40869745f45f69749b46340845f40840a59040a4b156e4b14b15904b140a56e40a4b13ff3ff40a45840a40a3ff40a4b145845a40a47a40a69745f45f69747a46140a45f40a4b140840840a4fd40a40a40840a4b14fd4b15e23334a037756e4a062a3335763773ff3ff37754054069745f45f69754054037745f45f32c4fd4fd1004084081274fd4fd32c40840832c4b14b10e740a40a1254b14b132c40a40a⟩,
⟨90,7,[w 18,w 4,w 17,w 24,w 15],hints 0x1283ff56e3ff1235764a04a011e57656e4ac1183ff4a03ff37745f53b45f3775404a04a037754053b4a737745f4a045f37754045846437745f3ff3ff37745f4584053775403ff4051124084f340832c4fd4a04a010e4fd4f34a432c4084a040810a4fd3ff3ff32c4084584081014083ff40832c4fd45845d37740849b40837737745f45f37737749b46337740845f4080f940a4a040a32c4b14f34b20f54b14a04b132c40a4f340a0f14b13ff3ff32c40a45840a0e840a3ff40a32c4b145845a37740a47a40a37737745f45f37737747a46132c40a45f40a32c4b140840832c40a4fd40a32c40a40840a32c4b14fd4b1⟩,
⟨91,4,[w 912,w 44,w 41,w 36,w 42],hints 0x3b24a03d03b24614a04a74614643b23bc3bc5524a04a24a23b23af3b24b44b44614624623ca4b24b13ca3b23ca3ca45a3ca4615563ca3c83ca3ca4b1⟩,
⟨91,5,[w 154,w 44,w 41,w 270,w 36,w 42],hints 0x3b24a03d03b23ca4b24b13ca3b23ca3ca4b14614a04a74614883b23bc3bc45f3ca5524a04a24a23af3b24b43ca4b13ca4b14b446154346156e4a056e4a045a3b212a3ca37d3ca4615564615563c83c8⟩,
⟨91,6,[w 44,w 41,w 270,w 36,w 42],hints 0x32e3b256e3b232e5764a04a032e57656e4ac32e3b24a03b237d3ca4a03ca37d4b156e4b237d4b14a04b137d3ca56e3ca37d4b13b23b237d3ca5763ca37d3ca3b23ca37d4b15764b132e46153d46132e5564a04a032e55653d4a732e4614a046132e55645a45a32e4613b23b232e46145a3bc32e5563b23bc37d37d32c45f37d4613ca3ca32e3c85523c832c4b44a04a032e4b45524a232c3c84a03c812b4b43b23b232c3c845a3c83543c83b23c832c4b445a45c37d57e3ca3ca32c3c84b13c83543c83ca3ca32c57e4b14b132e3c85563c832c32e46146132e32e55654332c3c84613c8⟩,
⟨91,6,[w 518,w 44,w 41,w 36,w 42],hints 0x32e3b256e3b232e5764a04a032e57656e4ac32e3b24a03b232e45f53d45f32e5404a04a032e54053d54032e45f4a045f32e54045a46432e45f3b23b232e45f45a45f32e5403b23b232c3c85523c832c4b44a04a032c4b45524a232c3c84a03c832c4b43b23b232c3c845a3c832c3c83b23c832c4b445a45c32c3c848b3c832c32c45f45f32c32e48b46232c3c845f3c832c3ca4a03ca32c4b153d4b232c4b14a04b132c3ca53d3ca32c4b13b23b232c3ca45a3ca32c3ca3b23ca32c4b145a45a37d37d37d46137d3ca45f3ca32c4b13c83c832c3ca57e3ca32c3ca3c83ca32c4b157e4b1⟩,
⟨91,5,[w 43,w 41,w 427,w 172,w 36,w 42],hints 0x57d4a04ac4ac53e4a04a24a24b457657836b4a032e4a03b23b23c83c84624a05424625424624625425404625424624625423ca4b24b13ca4b13ca3ca4b14b13ca3ca4b14b13ca3ca4b13ca4625433ca⟩,
⟨91,5,[w 426,w 43,w 41,w 172,w 36,w 42],hints 0x57d4a04ac4ac3c84a053e3c83af3c85764624a054246254246246254245f3c83ca4b24b13ca4b13ca3ca4b13c83ca3ca4b13ca4625433ca53e4a053e4a03b23b24b43c854246254246232c3ca6103ca⟩,
⟨91,6,[w 43,w 41,w 172,w 36,w 42],hints 0x32e3b256e3b232e5764a04a032e57656e4ac32e3b24a03b232e3c853e3c832e4b44a04a032e4b453e4a232e3c84a03c833a4b43b23b212f3c85763c833a3c83b23c812e4b45764b432e46253e46232e5424a04a032e54253e54232e4624a046232e54245b45b32e4623b23b232e46245b3bc32e5423b23bc32c32c32c45f6104623c83c86103ca4a03ca32c4b153e4b26104b14a04b132c3ca53e3ca6104b13b23b232c3ca45b3ca6103ca3b23ca32c4b145b45c6104b13c83c832c3ca57e3ca6103ca3c83ca32c4b157e4b16103ca54c3ca32c32e46246261032e54c54332c3ca4623ca⟩,
⟨91,5,[w 43,w 44,w 41,w 427,w 36,w 42],hints 0x57d4a04ac4ac36b4a032e4a03b23b248b4a04a748b54048b48b54045f45f48b5405504a04a24a24b45765784b43c83c832e4b448b5404624623ca4b24b13ca4b13ca3ca4b14b13ca3ca4b13ca48b5563ca4b13ca3ca4b1⟩,
⟨91,5,[w 426,w 43,w 44,w 41,w 36,w 42],hints 0x57d4a04ac4ac45f4a053b45f46446445f5553c84a053e3c83af3c83c85763c845f4623c83ca4b24b13ca4b13ca3ca4b13ca45f4613ca3c83ca3ca4b153b4a053b4a03b23b254045f55545f4b43c832e3c832c3ca37d3ca⟩,
⟨91,6,[w 43,w 44,w 41,w 172,w 36,w 42],hints 0x3b256e3b25764a04a057656e4ac3b24a03b232e53b53b32e4a04a032e53b53b32e4a04a033a3b23b213257657633a3b23b213157657648b53b48b5554a04a055553b53b48b4a048b55545845848b3b23b248b4583bc5553b23bc32c32c45f48b37d45f32e55055032c4a04a032e55053e32c4a04a033a3b23b232c45845833a3b23b232c45845b32e32c3c861037d3c832e48b48b32c32c32c32c32c4623ca4a03ca4b153b4b24b14a04b13ca53b3ca4b13b23b23ca4583ca3ca3b23ca4b145845a4b137d4b13ca32c3ca3ca37d3ca4b132c4b13ca5603ca32c48b48b32e5605563ca48b3ca4b16104b13ca32c3ca3ca6103ca4b132c4b1⟩,
⟨91,6,[w 498,w 43,w 41,w 36,w 42],hints 0x32e3b256e3b232e5764a04a032e57656e4ac32e3b24a03b232e45f53e45f32e5404a04a032e54053e4a932e45f4a045f32e54045b46432e45f3b23b232e45f45b45f32e5403b23b26453ca4a03ca32c4b153e4b26454b14a04b132c3ca53e3ca6454b13b23b232c3ca45b3ca6453ca3b23ca32c4b145b45c6453ca47a3ca32c32c45f45f64532e47a46132c3ca45f3ca32c3c832c3c832c4b44a04a032c4b432c4a232c3c84a03c832c4b43b23b232c3c845b3c832c3c83b23c832c4b445b45b32c32e32c4626453c845f3c832c57e3ca3ca6453c84b13c86453c83ca3ca32c57e4b14b1⟩,
⟨91,5,[w 727,w 43,w 44,w 41,w 36,w 42],hints 0x3b24a03d03b25444a04a74a74643b24583b23c84a053e3c83b23c83c845b3c854033a3c83ca4b24b13ca3b23ca3ca45a3ca5403543ca3c83ca3ca4b156e4a056e4a03b24583b245845f45f3c84b43c86453ca4b13ca4b1⟩,
⟨91,5,[w 43,w 44,w 41,w 36,w 793,w 42],hints 0x5504a03b24a04ac3b23b25765b33b245f4a04a745f45f55555545f4643b23bc3bc3c84a04a23c83c84b457e3c83b23c83c845b3c845f4623c83ca4b24b13ca3ca5b85b83ca3b23ca3ca45a3ca45f4613ca3c83ca3ca4b1⟩,
⟨91,6,[w 43,w 44,w 41,w 36,w 497,w 42],hints 0x33a55055032e4a04a032e5505501364a04a03b256e3b25b34a04a05b356e3d03b24a03b232c32c4583b237d3b245f53b45f5404a04a054053b4a745f4a045f54013554045f32e45f45f33a45f54032e54054048748745f3b23b245f4873bc5403b23bc3c85503c857e4a04a057e5505503c84a03c833a32c4b43c837d3c833a3b23b23c832c3c832c32c45b3c848b3c832c45f45f33a48b4623c845f3c83ca4a03ca4b153b4b24b14a04b13ca53b3ca4b137d4b13ca32c3ca3ca37d3ca4b132c4b14b13b23b23ca4873ca3ca3b23ca4b14874883ca47a3ca32c45f45f35447a4613ca45f3ca4b13c83c83ca57e3ca3ca3c83ca4b157e4b1⟩,
⟨91,5,[w 43,w 44,w 41,w 877,w 36,w 42],hints 0x3b24a03d03b253b4a053b4a04583b24583b245f4a053b45f4583b245f3b248b45f5504a04a24a23b23af3b245b4b46453c83c848a45f33a45f3ca4b24b13ca3b23ca3ca45a3ca32c37d3ca3ca45f4613ca4b13ca3ca4b1⟩,
⟨91,5,[w 43,w 44,w 496,w 41,w 36,w 42],hints 0x3b257d56e3b245f54054045f4643b23bc3bc4a04a05b33b25763b254045f54045f3c84b44b43c83b23c83c845b3c845f4623c83c84b44b43c83ca4b14b13ca3b23ca3ca45a3ca45f4613ca3ca4b14b13ca3c83ca3ca4b1⟩,
⟨91,6,[w 154,w 43,w 44,w 41,w 36,w 42],hints 0x3b256e3b25b34a04a05b356e3d03b24a03b245f53b45f5404a04a054053b4a745f4a045f54048748745f3b23b245f4873bc5403b23bc33a5505504b44a04a04b45504a232c4a04a232c32c3af33a3b23b24b432c4b44b448b48b32c45f45f33a48b48b4b445f45f3ca4a03ca4b153b4b24b14a04b13ca53b3ca4b13b23b23ca4873ca3ca3b23ca4b14874883ca47a3ca32c45f45f12b47a4613ca45f3ca4b14b44b13ca32c3ca3ca4b43ca4b132c4b113956e56e32e4a04a032e56e56e33a4a04a032c32c45837d3b23b232e45f45f33a48b48b13845f45f32e48b48b32c33a3c837d4b43c832c32c32c37d3ca3ca37d33a37d32c3ca3ca⟩,
⟨91,5,[w 43,w 44,w 41,w 36,w 493,w 42],hints 0x4a04a056e55056e5504ac4ac3b23b245f54054045f55545f45f55554045f45f5403c854f5503c832e3c83c84b433a3c83c85763c845f4623c83ca4b14b13ca37d3ca3ca32c4b13ca3ca4b13ca45f4613ca3c83ca3ca4b1⟩,
⟨91,5,[w 43,w 477,w 44,w 41,w 36,w 42],hints 0x57d4a05764a045f4a04a745f54045f45f5403c84a04a23c84b43c83c84b43c845f4623c832c4a056e4a03b23b245f54045f5403c84b43c84b43ca4b24b13ca4b13ca3ca4b13ca45f4613ca3c83ca3ca4b14b13ca3ca4b1⟩,
⟨91,5,[w 88,w 208,w 43,w 44,w 41,w 36],hints 0x4643b23bc3bc3b23c83c845b3c845f4623c83b23ca3ca45a3ca45f4613ca3c83ca3ca4b157d3b256e3b254045f54045f4b43c84b13ca4b13ca3d03b254045f54045f54f3c85503c84b13ca4b13ca4a04a032c550⟩,
⟨91,6,[w 208,w 43,w 44,w 41,w 36,w 42],hints 0x3b213d3b257655055057632e3d03b25503b245f55045f54032e54054055054045f32e45f54045846445f3b23b245f4583bc5403b23bc32c32c54f32e5505503c832c3c833a3b23b23c84583c83c83b23c832c45845b3c848b3c832c45f45f32e48b4623c845f3c83ca55c3ca4b15504b14b155c4b13ca5503ca4b13b23b23ca4583ca3ca3b23ca4b145845a3ca47a3ca32c45f45f32e47a4613ca45f3ca4b13c83c83ca32c3ca3ca3c83ca4b132c4b132c32c4a037d5504a013c57657633a3b23b213b57657633a3b23b232e54054032e45f45f32e54054032e45f45f32c32e4b437d3c83c832c4b14b137d3ca3ca37d4b14b132c3ca3ca⟩,
⟨91,5,[w 434,w 43,w 44,w 36,w 458,w 42],hints 0x5444a04a74a74584a056e4584644643c84a04a23c84b43c83c84b44873c83c845b3ca4b24b13ca4b13ca3ca4b14763ca3ca45a3c83ca3ca4b145f4a056e45f37d45f3bc3bc3c84623c845f3ca4613ca45f⟩,
⟨91,6,[w 43,w 44,w 41,w 36,w 458,w 42],hints 0x32e53b53b32e4a04a032e53b53b32e4a04a045856e45832e4a04a032e56e56e4584a045832e32e3b245837d3b245f53b45f5cd4a04a05cd53b53b45f4a045f13f32e54045f37d45f13f45845845f32e45f32e32e3bc3c85503c84b44a04a04b45504a23c84a03c84b433a4b43c832c3c83c833a3c84b432c4b44b44874873c84583c83c84873c84b445845b3c848b3c832e45f45f32e48b4623c845f3c83ca4a03ca4b153b4b24b14a04b13ca53b3ca4b137d4b13ca32c3ca3ca37d3ca4b132c4b14b14764763ca4583ca3ca4763ca4b145845a3ca47a3ca32e45f45f32e47a4613ca45f3ca4b13c83c83ca57e3ca3ca3c83ca4b157e4b1⟩
]
def nb10 : Array Node := #[
⟨91,6,[w 434,w 43,w 44,w 41,w 36,w 42],hints 0x45856e45832e4a04a032e56e56e4584a045832e53b5445404a04a054053b4a732e4a04a732e32e46413f45845854032e5403c85503c84b44a04a04b45504a23c84a03c84b44874873c84583c83c84873c84b445845b3c85553c832e54054032e5555423c85403c83ca4a03ca4b153b4b24b14a04b13ca53b3ca4b14764763ca4583ca3ca4763ca4b145845a3ca5603ca32e54054032e5605563ca5403ca4b13c83c83ca57e3ca3ca3c83ca4b157e4b132e56e56e32e4a04a032e56e56e32e4a04a032e32e3b237d4583b232e13f45f37d54045f32c3c83c833a4b44b433a3c83c832c4b44b432c3ca3ca37d4b14b137d3ca3ca32c4b14b1⟩,
⟨91,6,[w 43,w 44,w 41,w 768,w 36,w 42],hints 0x3b237f3b237f4a04a037f37f4ac32e37f56e37d4a04a032e32e57637d3b23b245f53b45f5404a04a054053b4a745f4a045f54045846445f3b23b245f4583bc5403b23bc45f32e45f5cd32e5cd5cd32e5cd45f32e45f3c85503c84b44a04a04b45504a23c84a03c84b43b23b23c84583c83c83b23c84b445845b3c833a3c857e32c57e57e33a57e3c832c3c83c848b3c832e45f45f32e48b4623c845f3c83ca4a03ca4b153b4b24b14a04b13ca53b3ca4b13b23b23ca4583ca3ca3b23ca4b145845a3ca37d3ca5b832c5b85b837d5b83ca32c3ca3ca47a3ca32e45f45f32e47a4613ca45f3ca4b13c83c83ca57e3ca3ca3c83ca4b157e4b1⟩,
⟨91,6,[w 88,w 43,w 44,w 41,w 36,w 42],hints 0x32e32e57d37f56e56e3b237f3b245f32e45f54056e54054032e54045f56e45f54045846445f3b23b245f4583bc5403b23bc3c813d3c84b456e4b44b432e4b43c856e3c84b43b23b23c84583c83c83b23c84b445845b3c848b3c832e45f45f32e48b4623c845f3c83ca5903ca4b156e4b14b15904b13ca56e3ca4b13b23b23ca4583ca3ca3b23ca4b145845a3ca47a3ca32e45f45f32e47a4613ca45f3ca4b13c83c83ca57e3ca3ca3c83ca4b157e4b137f37f4a037d56e4a037f37f57637d3b23b232e54054032e45f45f32e54054032e45f45f32c4b44b433a3c83c833a4b44b432c3c83c832c4b14b137d3ca3ca37d4b14b132c3ca3ca⟩,
⟨91,7,[w 43,w 44,w 41,w 36,w 42],hints 0x1433b256e3b232e5764a04a032e57656e4ac1423b24a03b232e45f53b45f32e5404a04a032e54053b4a732e45f4a045f14154045846432e45f3b23b214045f4583bc32e5403b23bc13e3c85503c832c4b44a04a032e4b45504a232c3c84a03c813a4b43b23b232c3c84583c81373c83b23c832c4b445845b32e3c848b3c832c13445f45f13313048b46232c3c845f3c837d3ca4a03ca32c4b153b4b237d4b14a04b132c3ca53b3ca37d4b13b23b232c3ca4583ca37d3ca3b23ca32c4b145845a37d3ca47a3ca32c12d45f45f37d12c47a46132c3ca45f3ca32c4b13c83c832c3ca57e3ca32c3ca3c83ca32c4b157e4b1⟩,
⟨92,5,[w 4,w 16,w 23,w 219,w 14,w 342],hints 0x4f340a40a4c440a7294b84c44c44f540a3ff40a4683ff4b84c03ff4673ff46b40a46c40a46b4b84bc46b54846b46b4c44803ff40540540a40940a32f4094b84b94094fe4094094c43ff40940948140946b46d409⟩,
⟨92,5,[w 19,w 4,w 16,w 219,w 14,w 133],hints 0x4b83ff3ff4673ff7364c05854c04fb4803ff40540546b4c054846b54846b46b5483ff4094094814094c04fe4094fe4094094fe40946b46d4093ff40a40a46840a4be4c040a4c440a40a46b46c40a40940a40a4fe⟩,
⟨92,5,[w 99,w 19,w 4,w 16,w 219,w 14],hints 0x4b84f34b84f346b4b84bc46b54846b46b5484094b84b94094fe4094094fe40946b46d40940a4f34b840a4c440a40a46b46c40a40940a40a4fe4c03ff4673ff3ff4804054054093ff40948140a3ff40a468⟩,
⟨92,4,[w 19,w 4,w 23,w 485,w 14],hints 0x46b4b84bc46b3ff4bc4fb3ff3ff46f4054054094bc4bd40940946b46d4093ff40940946940a4bb4bc40a40a46b46c40a3ff40a40a46840940a40a4fe⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 482,w 14],hints 0x4b84b83ff4f34fb3ff3ff5857363ff46b4f34f746b46b37814846b46f3ff4054054095024fe40940932f3714093ff40940946940946b46d40940a4f34f540a40a4c472940a3ff40a40a46840a46b46c40a40940a40a4fe⟩,
⟨92,5,[w 574,w 19,w 4,w 16,w 23,w 14],hints 0x3ff4f35853ff46b4f34f746b4803ff4054054095024fe4093ff40940948140946b46d40940a4c54c440a3ff40a40a46840a46b46c40a40940a40a4c44b84b83ff4673ff58546b54846b5484094fe4094fe40a4c440a4c4⟩,
⟨92,5,[w 481,w 19,w 4,w 16,w 23,w 14],hints 0x3ff4b84c03ff46b4b84bc46b46f3ff4054054094b84b94093ff40940946940946b46d40940a4c54b840a3ff40a40a46840a46b46c40a40940a40a4fe4f34b85853ff54846b54846b4fe4094fe4094c440a⟩,
⟨92,6,[w 19,w 4,w 16,w 23,w 219,w 14],hints 0x14b4b84b814a4f34f33354b84b81494f34f33ff5803ff1474b84b81465804c03ff4b83ff32f64a4673ff3783ff46b54546b5484b84b85485454bc46b4b846b54861654846b37846b46b61646b54837854854848048046b3ff3ff46b4804055483ff4054094f34094fe4b84b84fe4f34b94094b84094fe32f4fe40932f40940932f4094fe32f4fe4fe3ff3ff4094804094093ff4094fe48048140949b40961646b46b61649b46d40946b40940a4b840a32f4f34f31454b84b840a4f340a34d67c4c440a37840a34d3ff3ff40a32f40a32f32f46840a48240a61646b46b61648246c40a46b40a32f40940940a4fe40a40a40940a32f4fe4fe⟩,
⟨92,4,[w 19,w 243,w 16,w 14,w 133],hints 0x4b83ff4693ff40540546d4c054846d3ff4094094814094c04fe40940948246d4093ff40a40a46a40a4c44c440a40a46d48240a40940a40a4c4⟩,
⟨92,4,[w 99,w 19,w 243,w 16,w 14],hints 0x46d4b84bc46d4094b84b940940948246d40940a4c54c440a40a46d48240a40940a40a4c44c03ff3ff4694054054093ff40948140a3ff40a46a⟩,
⟨92,5,[w 19,w 243,w 16,w 23,w 14],hints 0x3ff5833ff14e4b84b814d5834c03ff4b83ff46d54546d5484b84b85485454bc46d4b846d54846946946d3ff3ff46d4694055483ff4054094f34094fe4b84b84fe4f34b94094b84094fe3ff3ff4094804094093ff4094fe48048140946d40973248248273246d46d40948240940a4b840a4c44f34c54c44b84c440a4f340a4c43ff3ff40a46940a40a3ff40a4c446946a40a48240a73246d46d73248248240a46d40a4c440940940a4fe40a40a40940a4c44fe4c4⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 14,w 526],hints 0x4b84b83ff4675853ff3ff5854fb3ff48246b46b48246b54854846b4803ff4054054094fe4fe4094094fe4fe4093ff40940948140946b46d4097d84c440a40a59d4c44c45803ff3fd3ff4c448246b48246b4094fe4094c4⟩,
⟨92,5,[w 19,w 525,w 4,w 16,w 23,w 14],hints 0x3ff58a5803ff46b54854846b46f3ff4054054094fe4fe4093ff40940946940946b46d4094b84b87893ff5853ff54846b54846b4fe4094fe40940a4c44c440a3ff40a40a46840a46b46c40a40940a40a4c440a4c44c440a⟩,
⟨92,5,[w 218,w 455,w 4,w 16,w 23,w 14],hints 0x3ff4c54c03ff46b4c54bc46b4843ff4054054094c54b940940b40b40948140946b46d4094f54c54c43ff5a33ff4c446b54846b4c44094fe40940a4c559d40a46840a40a46c46b40a32f40a40a40940a4c47d840a⟩,
⟨92,5,[w 218,w 19,w 4,w 16,w 14,w 133],hints 0x4b83ff4803ff40540546b4c054846b3ff4094094814094c04fe40940946b46d4093ff3fd3ff32f4c04c44c458048246b48246b4094fe4094c44673ff5804c04fb4c046b48246b48258540914d40940a40a⟩,
⟨92,5,[w 99,w 218,w 19,w 4,w 16,w 14],hints 0x46b4b84bc46b4094b84b940940946b46d4094c54c54c44f548246b48246b4094fe4094c458a4b85854b846b48246b48258540914e40940a40a4c03ff3ff4804054054093ff4094813fd3ff3ff4c43ff4677893ff⟩,
⟨92,6,[w 218,w 19,w 4,w 16,w 23,w 14],hints 0x3ff5803ff1544b84b81535804c03ff4b83ff46b54546b5484b84b85485454bc46b4b846b54848048046b3ff3ff46b4804055483ff4054094f34094fe4b84b84fe4f34b94094b84094fe3ff3ff4094804094093ff4094fe48048140949b40967c46b46b67c49b46d40946b4091524b84c54c44f34c54c44b84c432f4f34f532f32f3fd34d3ff3ff4c432f4c44c448248267c46b46b67c4824824c446b46b4c440940932f4fe4fe32f4094094c44fe4c415158058034c4b84b81505805803354b84b85cf32f4673783ff3ff37846b46b67c48248267c46b46b37848248232f32f32f32f40940932f34d14f32f40940961634d40a3784c440a⟩,
⟨92,5,[w 568,w 19,w 16,w 23,w 14],hints 0x3ff59f3ff5854b84b858559f4c03ff4b83ff46d54d46d5484b84b854854d4bc46d4b846d54846946f46d3ff3ff46d4694055483ff40540a4b840a4c45024c44c44b84c440a50240a4c43ff40b40a46940b40a3ff40a4c446946a40a48240a7da46d46d7da48248240a46d40a4094b84094fe5024b94fe4b84b84095024094fe4804814093ff4094094804094fe3ff3ff4094824097da46d46d7da48248240946d4094fe4c44c440940a40a4094c44094fe40a40a⟩,
⟨92,5,[w 19,w 4,w 16,w 517,w 23,w 14],hints 0x4674b84fb4675804b859f4b83ff3ff46b4b84bc46b46f46f46b54846b48248246b4094b84b94094994094094694fe4094094fe40946b46d4094c54c54c44f54c446746846840a40a7294c448246b48246b4094fe4094c4⟩,
⟨92,5,[w 751,w 19,w 4,w 16,w 23,w 14],hints 0x4674b858046746b4b84bc46b46f46f46b5484094b84b940949940940946940946b46d40940a4c44c440a3fd40a40a46740a46b46c40a40940a40a4c44b84f34b85803ff3ff54846b54846b4fe4094fe4094c440a4c440a⟩,
⟨92,6,[w 19,w 4,w 16,w 23,w 14,w 342],hints 0x32f6504f34b83784b84671584673ff34c3ff3ff3353ff4671574673ff59f3ff5854b84b858559f4c03ff4b83ff46b61c46b48237848248261c48246b37846b46b54d46b5484b84b854854d4bc46b4b846b54846746f46b3ff3ff46b4674055483ff40534c32f15640932f40940932f40932f32f32f4095104094fe4b84b84fe5104b94094b84094fe3ff3ff4094674094093ff4094fe46746940949b40961c46b46b61c49b46d40946b40934c68840a4c437840a34c4b84b84c432f4c432f32f4f54c43ff3ff32f4674671453ff3ff4c44674674c448248261c46b46b61c4824824c446b46b4c440940932f4fe4fe32f4094094c44fe4c4⟩,
⟨92,4,[w 697,w 19,w 4,w 23,w 14],hints 0x46f4bc4fb46f4094bc4bd40949c40940946f40a4c54bc40a48440a40a46f40940a40a4fe46b4bc54846b40540546b46f40946d40946b40a46c40a46b⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 513,w 14],hints 0x4f34b85804b85804b84fb4b83ff3ff46b4b84bc46b15a46b46b37854846b46b5484094b84b940937240940932f4fe4094094fe40946b46d40940a4c54b840a7d840a40a4c45a340a40a58540a46b46c40a40940a40a4fe⟩,
⟨92,5,[w 622,w 19,w 4,w 16,w 23,w 14],hints 0x58a4b85854b846b4b84bc46b54846b46b5484094b84b94094fe4094094fe40946b46d40940a4c54c440a4c440a40a4c440a46b46c40a40940a40a4c459f4b85804b83ff3ff46b54846b5484094fe4094fe40a4c440a4c4⟩,
⟨92,6,[w 455,w 19,w 4,w 16,w 23,w 14],hints 0x3ff59f3ff5854b84b858559f4c03ff4b83ff46b54d46b5484b84b854854d4bc46b4b846b54846746f46b3ff3ff46b4674055483ff4054095104094fe4b84b84fe5104b94094b84094fe3ff3ff4094674094093ff4094fe46746940949b40968846b46b68849b46d40946b40932f32f4c534c4b84b840a32f40a1523ff3ff40a46740a40a3ff40a32f46746840a48240a68846b46b68848246c40a46b40a32f40940940a4fe40a40a40940a32f4fe4fe5d732f4f33784b84b815c58558514b3ff3ff15b5855853353ff3ff37854854868846b46b68854854837846b46b32f4fe4fe32f40940932f4fe4fe32f40940961c34c4c437840a40a⟩,
⟨92,5,[w 19,w 16,w 23,w 213,w 14,w 453],hints 0x4b84094094fe40972f4f34fe4b94b94093ff4094693ff4f34fb3ff4673ff46b40946d40946b4f34f746b54846b46b4fe4993ff40540540940a40a32f40a4c44c440a4c440a40a4c43ff40a40a49a40a46b46c40a⟩,
⟨92,5,[w 19,w 4,w 16,w 213,w 14,w 133],hints 0x4b83ff3ff4673ff7384fb5854c04c04993ff40540546b4fb54846b54846b46b5483ff4094094694094fa4fb4094fe40940946b46d4093ff40a40a49a40a4c44c440a4c440a40a4c440a46b46c40a40940a40a4c4⟩,
⟨92,5,[w 99,w 19,w 4,w 16,w 213,w 14],hints 0x4f34b84f34b846b4b84bc46b54846b46b5484094b84f34094fe40940946b46d40940a4c54c440a4c440a40a4c440a46b46c40a40940a40a4c44fb3ff4673ff3ff4994054054093ff40946940a3ff40a49a⟩
]
def nb11 : Array Node := #[
⟨92,4,[w 19,w 4,w 23,w 930,w 14],hints 0x46b4b84bc46b3ff4b84c03ff3ff46f4054054094b84b940940946b46d4093ff40940946940a4c54c440a40a46b46c40a3ff40a40a46840940a40a4c4⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 507,w 14],hints 0x4f34b83ff4b84c03ff3ff5857383ff46b4b84bc46b46b37816146b46f3ff4054054094b84b94094094fe72f4093ff40940946940946b46d40940a4c54c440a40a32f35840a3ff40a40a46840a46b46c40a40940a40a4c4⟩,
⟨92,5,[w 694,w 19,w 4,w 16,w 23,w 14],hints 0x3ff4b85853ff46b4b84bc46b4993ff4054054094b84fe4093ff40940946940946b46d40940a4c54c440a3ff40a40a49a40a46b46c40a40940a40a4c44f34b83ff4673ff58546b54846b5484094fe4094fe40a4c440a4c4⟩,
⟨92,5,[w 923,w 19,w 4,w 16,w 23,w 14],hints 0x3ff4f34fb3ff46b4f34f746b46f3ff4054054095024f34093ff40940946940946b46d40940a4c44c440a3ff40a40a46840a46b46c40a40940a40a4c44b84b85853ff54846b54846b4fe4094c440a4c440a⟩,
⟨92,6,[w 19,w 4,w 16,w 23,w 213,w 14],hints 0x1644f34f31634b84b83354f34f31624b84b83ff5803ff1604b84b815f5804fb3ff4b83ff32f64d4673ff3783ff46b54546b5484b84b85485454bc46b4b846b54861954846b37846b46b61946b54837854854849949946b3ff3ff46b4994055483ff4054094f340932f4b84b815e4f34f34094b84093486834fe4093784093483ff3ff40932f40932f32f46940949b40961946b46b61949b46d40946b40940a4b840a4c44f34c54c44b84c440a4f340a4c432f4c440a32f40a40a32f40a4c432f4c44c43ff3ff40a49940a40a3ff40a4c449949a40a48240a61946b46b61948246c40a46b40a4c440940940a32f40a40a40940a4c432f4c4⟩,
⟨92,4,[w 246,w 4,w 16,w 14,w 133],hints 0x4b83ff4683ff40540546c4c054846c3ff40940946a4094c04fe40940946c49b4093ff40a40a49a40a4c44c440a40a49b46c40a40940a40a4c4⟩,
⟨92,4,[w 99,w 246,w 4,w 16,w 14],hints 0x46c4b84bc46c4094b84b940940946c49b40940a4c54c440a40a49b46c40a40940a40a4c44c03ff3ff4684054054093ff40946a40a3ff40a49a⟩,
⟨92,5,[w 246,w 4,w 16,w 23,w 14],hints 0x3ff5823ff1674b84b81665824c03ff4b83ff46c54546c5484b84b85485454bc46c4b846c54846846846c3ff3ff46c4684055483ff4054094f34094fe4b84b84fe4f34b94094b84094fe3ff3ff4094684094093ff4094fe46846a40949b40972c46c46c72c49b49b40946c40940a4b840a4c44f34c54c44b84c440a4f340a4c43ff3ff40a49940a40a3ff40a4c449949a40a46c40a72c49b49b72c46c46c40a49b40a4c440940940a4fe40a40a40940a4c44fe4c4⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 14,w 506],hints 0x4b84b83ff4675853ff3ff5854c03ff49b46b46b49b46b54854846b4993ff4054057dc4fe4094095bd4fe4fe5803ff3f83ff4fe49b46b49b46b40a4c44c440a40a4c44c440a3ff40a40a49a40a46b46c40a4c440a40a4c4⟩,
⟨92,5,[w 19,w 4,w 638,w 16,w 23,w 14],hints 0x3ff58a5803ff46b54854846b46f3ff4054054b84b878b3ff5853ff54846b54846b4094fe4fe4093ff40940946940946b46d4094094fe4fe40940a4c44c440a3ff40a40a46840a46b46c40a40a4c44c440a40940a40a4c4⟩,
⟨92,5,[w 214,w 409,w 19,w 16,w 23,w 14],hints 0x3ff5024fb3ff46b5024f746b49c3ff40540540a4c44c440a40b40b40a49a40a46b46c40a4b94b94fe3ff5c03ff4fe46b54846b4c440a4c440a4095025bd40946940940946d46b40932f40a40940a4094fe7dc409⟩,
⟨92,5,[w 214,w 19,w 4,w 16,w 14,w 133],hints 0x4b83ff4993ff40540546b4fb54846b3ff3f83ff32f4fb4fe4fe58049b46b49b46b3ff40a40a49a40a4c44c440a40a46b46c40a4c440a40a4c44673ff5804fb4c04c046b49b46b49b40940958540a16640a⟩,
⟨92,5,[w 99,w 214,w 19,w 4,w 16,w 14],hints 0x46b4b84bc46b5024b84b94b949b46b49b46b40a4c54c440a40a46b46c40a4c440a40a4c458a4b85854b846b49b46b49b40940958540a16740a4fb3ff3ff4994054053f83ff3ff4fe40a3ff40a49a3ff46778b3ff⟩,
⟨92,6,[w 214,w 19,w 4,w 16,w 23,w 14],hints 0x3ff5803ff16d4b84b816c5804fb3ff4b83ff46b54546b5484b84b85485454bc46b4b846b54849949946b3ff3ff46b4994055483ff40516b4f35024fe4b84b84fe4f34b932f4b84b932f32f3f83483ff3ff4fe32f4fe4fe49b49b68346b46b68349b49b4fe46b46b40a4b840a4c44f34c54c44b84c440a4f340a4c43ff3ff40a49940a40a3ff40a4c449949a40a48240a68346b46b68348246c40a46b40a4c432f4c440a4fe40a40a32f40a4c44fe4c416a5805803484b84b81695805803354b84b85d432f4673783ff3ff37846b46b68349b49b68346b46b37849b49b6193484093784fe40932f32f32f32f40a40a32f34816832f40a40a⟩,
⟨92,5,[w 671,w 4,w 16,w 23,w 14],hints 0x3ff59f3ff5854c54c558559f4c03ff4c53ff46c54d46c5484c54c554854d4bc46c4c546c54846846f46c3ff3ff46c4684055483ff4054094f34094fe4c54c54fe4f34b94094c54094fe3ff40b40946840b4093ff4094fe46846a40949b4097d646c46c7d649b49b40946c40940a4f340a4c44c54c54c44f34c440a4c540a4c449949a40a3ff40a40a49940a4c43ff3ff40a49b40a7d646c46c7d649b49b40a46c40a4c44fe4c440a40940a40a4fe40a4c4409409⟩,
⟨92,5,[w 19,w 4,w 16,w 505,w 23,w 14],hints 0x4674b84c04675804b85be4b83ff3ff46b4b84bc46b46f46f46b54846b49b49b46b5024b84b94b94fe46746946940940972f4fe49b46b49b46b40a4c54c440a48040a40a4684c440a40a4c440a46b46c40a4c440a40a4c4⟩,
⟨92,5,[w 667,w 19,w 4,w 16,w 23,w 14],hints 0x4674f358046746b4f34f746b46f46f46b5484094fe4b94093f840940946740946b46d40940a4c44c440a48040a40a46840a46b46c40a40940a40a4c44b84b84f35803ff3ff54846b54846b4fe4094fe4094c440a4c440a⟩,
⟨92,6,[w 19,w 4,w 16,w 23,w 14,w 453],hints 0x32f6544b84f33784b84671714673ff3483ff3ff3353ff4671704673ff5be3ff5854f34f35855be4fb3ff4f33ff46b62346b49b37849b49b62349b46b37846b46b56346b5484f34f35485634f746b4f346b54846746f46b3ff3ff46b4674055483ff40534a68d4094fe37840934a4f34f34fe32f4fe32f32f4b94fe3ff3ff32f46746715e3ff3ff4fe4674674fe49b49b62346b46b62349b49b4fe46b46b34a32f16f40a32f40a40a32f40a32f32f32f40a51040a4c44f34c44c45104c440a4f340a4c43ff3ff40a46740a40a3ff40a4c446746840a48240a62346b46b62348246c40a46b40a4c432f4c440a4fe40a40a32f40a4c44fe4c4⟩,
⟨92,4,[w 666,w 19,w 4,w 23,w 14],hints 0x46f4f74c046f4095024f740949c40940946f40a4c44c440a48440a40a46f40940a40a4c446b4bc54846b40540546b46f40946d40946b40a46c40a46b⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 665,w 14],hints 0x4b84b85804f35804f34c04c03ff3ff46b4f34f746b17346b46b37854846b46b5484095024f34097dc4094094fe5c040940958540946b46d40940a4c44c440a37440a40a32f4c440a40a4c440a46b46c40a40940a40a4c4⟩,
⟨92,5,[w 19,w 661,w 4,w 16,w 23,w 14],hints 0x58a4b85854b846b4b84bc46b54846b46b5484094b84b94094fe4094094fe40946b46d4095be4b85804b83ff3ff46b54846b5484094fe4094fe40a4c54c440a4c440a40a4c440a46b46c40a40940a40a4c44c440a40a4c4⟩,
⟨92,6,[w 409,w 19,w 4,w 16,w 23,w 14],hints 0x3ff5be3ff5854f34f35855be4fb3ff4f33ff46b56346b5484f34f35485634f746b4f346b54846746f46b3ff3ff46b4674055483ff40532f32f50234a4f34f340932f40916b3ff3ff4094674094093ff40932f46746940949b40968d46b46b68d49b46d40946b40940a51040a4c44f34c44c45104c440a4f340a4c43ff3ff40a46740a40a3ff40a4c446746840a48240a68d46b46b68d48246c40a46b40a4c440940940a32f40a40a40940a4c432f4c45db32f4b83784f34b81755855851643ff3ff1745855853353ff3ff37854854868d46b46b68d54854837846b46b62334a4fe37840940932f4c44c432f40a40a32f4c44c432f40a40a⟩,
⟨92,5,[w 4,w 16,w 23,w 361,w 14],hints 0x40a4b840a4c44f34c54c44b84c440a4f340a3ff5823ff3354b84b83355824c03ff4b83ff46740a40a3ff4c43ff3ff40a40a4674c446846b54546b5484b84b85485454bc46b4b846b46b72946b48240a40a48272946c46b40a40a54846746f46b3ff3ff46b4674055483ff4054094f34094fe4b84b84fe4f34b94094b84094fe40a40a4094c440940940a40a4fe4c44c44fe3ff3ff4094674094093ff4094fe46746940949b40972946b46b72949b46d40946b409⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 361,w 14],hints 0x4b84f34b84f33ff4b84c03ff4673ff3ff46746b4b84bc46b46b48248246b46f3ff4054054094b84b94094fe4094094fe3ff40940946940946b46d4094b84f34b84f340a40a3ff4673ff46748246b48246b4094fe4094fe⟩,
⟨92,5,[w 19,w 16,w 23,w 446,w 14],hints 0x4094f34094fe4b84b84fe4f34b94094b84093ff5833ff3354b84b83355834c03ff4b83ff4674094093ff4fe3ff3ff4094094674fe46946b54546b5484b84b85485454bc46b4b846b46b72f46b49b40940949b72f46d46b40940954846746f46b3ff3ff46b4674055483ff40540a4b840a4c44f34c54c44b84c440a4f340a4c440940940a4fe40a40a40940a4c44fe4c44c43ff3ff40a46740a40a3ff40a4c446746840a48240a72f46b46b72f48246c40a46b40a⟩,
⟨92,5,[w 19,w 4,w 16,w 23,w 446,w 14],hints 0x4f34b84f34b83ff4b84c03ff4673ff3ff46746b4b84bc46b46b49b49b46b46f3ff4054054f34b84f34b84094093ff4673ff46749b46b49b46b40a4c54c440a4c440a40a4c43ff40a40a46840a46b46c40a4c440a40a4c4⟩,
⟨92,5,[w 19,w 4,w 23,w 784,w 14],hints 0x46b54546b5484b84b85485454bc46b4b846b3ff3353ff3354b84b83353354c03ff4b83ff3ff46b3ff46754846f46746b4053ff5484054094f34094fe4b84b84fe4f34b94094b840940949b40933546b46b33549b46d40946b4094fe3ff3ff4094674094093ff4094fe46746940a4b840a4c44f34c54c44b84c440a4f340a40a48240a33546b46b33548246c40a46b40a4c43ff3ff40a46740a40a3ff40a4c44674684c440940940a4fe40a40a40940a4c44fe4c4⟩,
⟨92,6,[w 19,w 4,w 16,w 812,w 23,w 14],hints 0x3ff3353ff3354b84b83353354c06983355803784b84b86603355853783ff3ff46b54546b5484b84b85485454bc46b4b846b54846746f46b3ff3ff46b4674055483ff40546b5e346b5e33783783355e317b46b37846b4094f34094fe4b84b84fe4f34b94094b84094fe3ff3ff4094674094093ff4094fe46746940933540933532f32f33517a17940932f40940949b4095e346b46b5e349b46d40946b40940a4b840a4c44f34c54c44b84c440a4f340a4c43ff3ff40a46740a40a3ff40a4c446746840a33540a33532f32f33517817740a32f40a40a48240a5e346b46b5e348246c40a46b40a4c440940940a4fe40a40a40940a4c44fe4c4⟩,
⟨92,5,[w 316,w 4,w 16,w 23,w 14],hints 0x3ff5803ff5854c54c55855804c03ff4c53ff46b54d46b5484c54c554854d4bc46b4c546b54848048446b3ff3ff46b4804055483ff4054095104094fe4c54c54fe5104b94094c54094fe3ff40b40948040b4093ff4094fe48048140949b4097d846b46b7d849b46d40946b40940a58040a4c44c54c54c45804c440a4c540a4c458546840a3ff40a40a58540a4c43ff3ff40a46b40a7d848246c7d846b46b40a48240a4c44fe4c440a40940a40a4fe40a4c4409409⟩,
⟨92,5,[w 316,w 19,w 4,w 16,w 23,w 14],hints 0x3ff4b84c03ff46b4b84bc46b4803ff4054054094b84b94093ff40940948140946b46d4094c54c54b85803ff3fd3ff58548246b48246b4094fe4094fe4f34b85804b84673ff5853ff46b48246b4824fe4094fe40940a40a⟩,
⟨92,5,[w 445,w 19,w 16,w 23,w 14],hints 0x3ff5803ff5855025025855804c03ff5023ff46b56346b5485025025485634f746b50246b54849949c46b3ff3ff46b4994055483ff40540a51040a4c45024c44c45104c440a50240a4c43ff40b40a49940b40a3ff40a4c449949a40a48240a7dc46b46b7dc48246c40a46b40a4095804094fe5024b94fe5804fe4095024094fe5854694093ff4094095854094fe3ff3ff40946b4097dc49b46d7dc46b46b40949b4094fe4c44c440940a40a4094c44094fe40a40a⟩,
⟨92,5,[w 445,w 19,w 4,w 16,w 23,w 14],hints 0x3ff4f34c03ff46b4f34f746b4993ff4054055025024f35803ff3f83ff58549b46b49b46b40a4c44c440a3ff40a40a49a40a46b46c40a4c440a40a4c44b84b85804f34673ff5853ff46b49b46b49b4094094c440a4c440a⟩
]
def nb12 : Array Node := #[
⟨92,5,[w 653,w 19,w 4,w 23,w 14],hints 0x46f58046f5855495495855804c046f54946f4095634094fe5494fe4fe5634fe4095494094fe49949c40946f4094094994094fe46f46f40a54d40a4c45494c44c454d4c440a54940a4c448048440a46f40a40a48040a4c446f46f4c440940940a4fe40a40a40940a4c44fe4c446b58046b5485494bc54858054846b54946b54858540546b46f40546b58546b54846f46f46b40940949b33546d49b40940946b33546b46b40a40a48233546c48240a40a46b33546b⟩,
⟨92,6,[w 19,w 4,w 16,w 23,w 14,w 133],hints 0x3356604b85803784b83356983ff5853783ff3355805805853355853353354c033562b18146b37846b46b62b46b62b37837846b62b46b54858054854862b54846b58046b54862b54846b58546b46b62b46b54858554833518017f40932f40940933540933532f32f4095be4094fe5804fe4fe5be4fe4095804094fe16c4fe40958540940915f4094fe5854fe40949b40962b46b46b62b49b46d40946b40933517e17d40a32f40a40a33540a33532f32f40a59f40a4c45804c44c459f4c440a58040a4c41534c440a58540a40a14640a4c45854c440a48240a62b46b46b62b48246c40a46b40a4c440940940a4fe40a40a40940a4c44fe4c4⟩,
⟨92,5,[w 19,w 652,w 4,w 16,w 23,w 14],hints 0x3ff4b84c03ff46b4b84bc46b4803ff4054054094b84b94093ff40940948140946b46d4094b84f34b84f33ff4673ff58546b54846b5484094fe4094fe40a4f34b840a3ff40a40a46840a46b46c40a40940a40a4fe4c440a⟩,
⟨92,5,[w 19,w 4,w 551,w 16,w 23,w 14],hints 0x3ff4b84fb3ff46b4b84bc46b4993ff4054054f34b84f34b83ff4673ff58546b54846b5484094b84f34093ff40940946940946b46d4094fe40940a4c54c440a3ff40a40a49a40a46b46c40a4c440a40a4c440940a40a4c4⟩,
⟨92,5,[w 99,w 236,w 19,w 4,w 16,w 23],hints 0x54846b46b5484fe4094094fe40946b46d4094c440a40a4c440a46b46c40a40940a40a4c45854b84b846b4bc46b4b84094b94094c540a4c440a3ff3ff46b54846b5484094fe4094fe40a4c440a4c43354b8⟩,
⟨92,5,[w 99,w 236,w 19,w 4,w 16,w 14],hints 0x46b54854846b4094fe4fe40940946b46d40940a4c44c440a40a46b46c40a40940a40a4c44b84b854846b54846b4fe4094fe4094c440a4c440a5803ff3ff46f4054054093ff40946940a3ff40a4683353ff⟩,
⟨92,6,[w 99,w 19,w 4,w 16,w 23,w 14],hints 0x18618558a5853355853354b84b846b54546b5484b84b85485454bc46b4b846b54866054846b58546b46b66046b5485855484094f34094fe4b84b84fe4f34b94094b84094fe16d4fe4095854094091604094fe5854fe40949b40966046b46b66049b46d40946b40940a4b840a4c44f34c54c44b84c440a4f340a4c41544c440a58540a40a14740a4c45854c440a48240a66046b46b66048246c40a46b40a4c440940940a4fe40a40a40940a4c44fe4c462b3355803784b84b85e33353ff3785853ff37846b46b66054854866046b46b37854854832f4094093484fe4fe18440940932f4fe4fe32f40a40a34c4c44c418340a40a32f4c44c4⟩,
⟨92,4,[w 648,w 19,w 16,w 23,w 14],hints 0x3ff4b84c03ff46d4b84bc46d46f3ff40540540a4c44c440a40b40b40a46a40a46d48240a4094b94b84094814094093ff40946d4824094c440a40940a⟩,
⟨92,5,[w 19,w 647,w 4,w 16,w 23,w 14],hints 0x3ff4b84c03ff46b4b84bc46b46f3ff4054054094b84b94093ff40940946940946b46d4094b84f34b85803ff4673ff46748246b48246b40918840932f4b84c44c44f53ff4673ff46748246b48246b4094fe4094c440a40a⟩,
⟨92,4,[w 809,w 4,w 16,w 23,w 14],hints 0x3ff4c54c03ff46c4c54bc46c46f3ff4054054094c54b940940b40b40946a40946c49b40940a4c54c440a49a40a40a3ff40a46c49b40a4c440a40a409⟩,
⟨92,5,[w 19,w 4,w 904,w 16,w 23,w 14],hints 0x3ff4f34fb3ff46b4f34f746b46f3ff4054054b84b84f35803ff4673ff46749b46b49b46b4f34fe4b94b93ff4673ff46749b46b49b46b40940940a4c44c440a3ff40a40a46840a46b46c40a18a40a40a32f4c440a40a4c4⟩,
⟨92,6,[w 236,w 19,w 4,w 16,w 23,w 14],hints 0x18618558a3355805803ff3353ff46b69846b54858054854869854846b58046b54846746f46b3ff3ff46b4674055483ff4054095be4094fe5804fe4fe5be4fe4095804094fe3ff3ff4094674094093ff4094fe46746940949b40969846b46b69849b46d40946b40940a59f40a4c45804c44c459f4c440a58040a4c43ff3ff40a46740a40a3ff40a4c446746840a48240a69846b46b69848246c40a46b40a4c440940940a4fe40a40a40940a4c44fe4c45e33354b83785804b862b3355853783ff3ff37854854869846b46b69854854837846b46b32f4fe4fe16440940918b4fe4fe32f40940932f4c44c414b40a40a1894c44c432f40a40a⟩,
⟨92,7,[w 19,w 4,w 16,w 23,w 14],hints 0x18c3ff5803ff1875854b84b81825855804c017c3ff4b83ff37846b54546b3785484b84b83785485454bc37846b4b846b37854846746f37846b3ff3ff37846b4674053785483ff4051764094f340932f4fe4b84b81724fe4f34b932f4094b840916e4fe3ff3ff32f4094674091654093ff40932f4fe46746937840949b40937837846b46b37837849b46d37840946b40915d40a4b840a32f4c44f34c51594c44b84c432f40a4f340a1554c43ff3ff32f40a46740a14c40a3ff40a32f4c446746837840a48240a37837846b46b37837848246c32f40a46b40a32f4c440940932f40a4fe40a32f40a40940a32f4c44fe4c4⟩,
⟨93,4,[w 645,w 116,w 120,w 114,w 108],hints 0x3cb3cb3c24ec3ff3b23b63b64063c23c63c63d43b23b33b33d73c23c33c34f151657b4f14e63b23d03b24ec3c24ec3c24e65104e94e94f14e64f1511⟩,
⟨93,5,[w 116,w 120,w 417,w 114,w 108,w 145],hints 0x56e4e65764e64e64ec4ec56e4ec5764f218e4e63314e63b23b23c23c25104e64e94e951657a57a5165144ec4ee4ee51634f33b5164e64f14f15114f15765774f14ec4f14f15154f133133b4f14f151657b4f1⟩,
⟨93,4,[w 116,w 120,w 114,w 108,w 699],hints 0x3b24e63d03b23c24ec4e63c23cb3cb3c24f25104e64e94e93ff3b23b63b64063c23c63c64e64f14f15113d43b23b33b33d73c23c33c34f151657b4f1⟩,
⟨93,5,[w 116,w 120,w 114,w 108,w 696,w 145],hints 0x4e63314e61903b24e63d03b25763b23c256e4e63c24ec3c23b23c24f25104e64e94e934951651633b3ff3b23b63b64063c23c63c64e64f14f151133b4f14f13313d43b23b33b33d73c23c33c34f151657b4f1⟩,
⟨93,5,[w 715,w 116,w 120,w 114,w 108,w 145],hints 0x56e4e65764e63c256e4e63c23cb3c25765104e64e94e951657a57a5164063c23c63c64e64f14f15114f15765774f13d73c23c33c34f151657b4f14e656e4e656e3b23b24ec3c251657a51657a4f133b4f1331⟩,
⟨93,5,[w 765,w 116,w 120,w 114,w 108,w 145],hints 0x3b24e63d03b24e64ec4ec56e3cb3b24ec5104e64e94e93ff3b23b63b65144ec4ee4ee4e64f14f15113d43b23b33b34ec4f14f15154f151657b4f156e4e656e4e65763b23c23c257a51657a5163314f133b4f1⟩,
⟨93,6,[w 116,w 120,w 114,w 108,w 145],hints 0x3313b256e3b23315764e64e633157656e3d03313b24e63b23313c24e63c23314ec56e4ec3314ec4e64ec3313c256e3c21934ec3b23cb1923c25763cb1913c23b23c218f4ec5764ec3313315105103315164e64e63315165104e93313314e64e933b5163ff3ff33b57a3b23b234957a3ff3b63495163b23b634957a4064063495163c23c23495164063c634957a3c23c63313314e64e63314f15104f13314f14e64f13313315105113314f13d43d43313313b23b233135a3d43b33314f13b23b333135e3d73d73314f13c23c23314f13d73c33313313c23c33314f15884f133133151651633134958857b3314f15164f1⟩,
⟨94,4,[w 695,w 121,w 123,w 119,w 107],hints 0x3cb3cb3c44d93fd3b03b43b44083c43c83c83d33b03b13b13d83c43c53c54de4ff59a4de4ce3b03cf3b04d93c44d93c44ce4f34d14d14de4ce4de4f4⟩,
⟨94,5,[w 121,w 123,w 417,w 119,w 107,w 140],hints 0x5904ce5964ce4ce4d94d95904d95964e21954ce32d4ce3b03b03c43c44f34ce4d14d14ff5995994ff4fd4d94dc4dc4ff33d3304ff4ce4de4de4f44de5965974de4d94de4de4fe4de32d3374de4de4ff59a4de⟩,
⟨94,4,[w 121,w 123,w 119,w 107,w 559],hints 0x3b04ce3cf3b03c44d94ce3c43cb3cb3c44e24f34ce4d14d13fd3b03b43b44083c43c83c84ce4de4de4f43d33b03b13b13d83c43c53c54de4ff59a4de⟩,
⟨94,5,[w 121,w 123,w 119,w 107,w 691,w 140],hints 0x4ce32d4ce1973b04ce3cf3b05963b03c45904ce3c44d93c43b03c44e24f34ce4d14d13304ff4ff3373fd3b03b43b44083c43c83c84ce4de4de4f43374de4de32d3d33b03b13b13d83c43c53c54de4ff59a4de⟩,
⟨94,5,[w 835,w 121,w 123,w 119,w 107,w 140],hints 0x5904ce5964ce3c45904ce3c43cb3c45964f34ce4d14d14ff5995994ff4083c43c83c84ce4de4de4f44de5965974de3d83c43c53c54de4ff59a4de4ce5904ce5903b03b04d93c44ff5994ff5994de3374de32d⟩,
⟨94,5,[w 527,w 121,w 123,w 119,w 107,w 140],hints 0x3b04ce3cf3b04ce4d94d95903cb3b04d94f34ce4d14d13fd3b03b43b44fd4d94dc4dc4ce4de4de4f43d33b03b13b14d94de4de4fe4de4ff59a4de5904ce5904ce5963b03c43c45994ff5994ff32d4de3374de⟩,
⟨94,6,[w 121,w 123,w 119,w 107,w 140],hints 0x32d3b05903b032d5964ce4ce32d5965903cf32d3b04ce3b032d3c44ce3c432d4d95904d932d4d94ce4d932d3c45903c419a4d93b03cb1993c45963cb1983c43b03c41964d95964d932d32d4f34f332d4ff4ce4ce32d4ff4f34d132d32d4ce4d13304ff3fd3fd3305993b03b03305993fd3b43304ff3b03b43305994084083304ff3c43c43304ff4083c83305993c43c832d32d4ce4ce32d4de4f34de32d4de4ce4de32d32d4f34f432d4de3d33d332d32d3b03b032d33e3d33b132d4de3b03b132d34b3d83d832d4de3c43c432d4de3d83c532d32d3c43c532d4de5a54de32d32d4ff4ff32d3305a559a32d4de4ff4de⟩,
⟨95,6,[w 463,w 135,w 401,w 327,w 250],hints 0x3313b256e3b233157651051033157656e3d03313b25103b233142c51e42c33152751051033152751e51233142c51042c33152741e43733142c3b23b233142c41e3bc3315273b23bc32c3c25103c232c51451e51432c51451051432c3c251e3c232c5143b23cb32c3c241e3cb32c3c23b23c232c51441e42632c3c25603c232c32c42c42c32c33156052d32c3c242c3c232c32c51051032c51651e51632c51651051632c33151e52032c5163ff3ff32c57a3b23b232c57a3ff3b632c5163b23b632c51645f45f32c33142c42c32c32c45f43032c51642c43032c57a40640632c5163c23c232c5164063c632c57a3c23c6⟩,
⟨96,6,[w 308,w 137,w 329,w 306,w 242],hints 0x32d3b05903b032d5964f34f332d5965903cf32d3b04f33b032d44e51e44e32d5274f34f332d52751e4f732d44e4f344e32d52743e45232d44e3b03b032d44e43e3ba32d5273b03ba32d3c44f33c432d4fd51e4fd32d4fd4f34fd32d3c451e3c43324fd3b03cb3323c443e3cb3323c43b03c43324fd43e44632d3c45553c432d32d44e44e32d32d55552c32d3c444e3c432d32d4f34f332d4ff51e4ff32d4ff4f34ff32d32d51e5203304ff3fd3fd3305993b03b03305993fd3b43304ff3b03b432d4ff47a47a32d32d44e44e32d32d47a45032d4ff44e4503305994084083304ff3c43c43304ff4083c83305993c43c8⟩,
⟨97,4,[w 126,w 102,w 105,w 683,w 90],hints 0x45f4f34f745f3e84f34fb3e83e84643e93e93ea5024fd3ea3ea45f4633ea3e83ea3ea45d3ef4f34f43ef3ef45f4603ef3e83ef3ef4593ea3ef3ef4fe⟩,
⟨97,5,[w 126,w 102,w 143,w 680,w 105,w 90],hints 0x3e84f34fb56e4f35763e845f4f34f745f4643e83e93e945f34319e45f3ea5024fd3ea3e83ea3ea45d3ea32c3573ea3ea45f4633ea3ef4f34f43ef3e83ef3ef4593ef32c32f3ef3ef45f4603ef3ea3ef3ef4fe⟩,
⟨97,4,[w 734,w 126,w 102,w 105,w 90],hints 0x4645444fb4643ea4fd4fd3ea49c3ea3ea4643ef54453c3ef46e3ef3ef4643ea3ef3ef4fe45f4f754045f3e93e945f4643ea4633ea45f3ef4603ef45f⟩
]
def nb13 : Array Node := #[
⟨97,5,[w 126,w 102,w 143,w 105,w 90,w 673],hints 0x4f34f33e83e856e5764fb1a045f45f34345f54054045f54045f45f54036d3ea3ea32c3ea4fd4fd3ea4fd3ea3ea4fd3ea45f4633ea32f3ef3ef32c3ef56e56f3ef5853ef3ef5773ef45f4603ef3ea3ef3ef4fe⟩,
⟨97,5,[w 629,w 126,w 102,w 143,w 105,w 90],hints 0x57d5764f345f4f34f745f54045f45f5403ea5024fd3ea4fd3ea3ea4fd3ea45f4633ea3ef4f34f43ef5853ef3ef5773ef45f4603ef3ea3ef3ef4fe56e4f33e83e845f54045f5403ea4fd3ea4fd3ef32f3ef32c⟩,
⟨97,5,[w 713,w 126,w 102,w 143,w 105,w 90],hints 0x57d56e3e845f54054045f4643e83e93e93ea4fd4fd3ea3e83ea3ea45d3ea45f4633ea3ef56e56f3ef3e83ef3ef4593ef45f4603ef3ea3ef3ef4fe4f34f35763e854045f54045f4fd3ea4fd3ea32c3ef32f3ef⟩,
⟨97,6,[w 126,w 102,w 143,w 105,w 90],hints 0x1a33e856e3e81a25764f34f31a157656e4fb19f3e84f33e834345f53b45f3435404f34f334354053b4f734345f4f345f34354045846434345f3e83e834345f4583e93435403e83e932c3ea4f33ea32c4fd53b50232c4fd4f34fd32c3ea53b3ea32c4fd3e83e832c3ea4583ea32c3ea3e83ea32c4fd45845d32c3ea49b3ea32c32c45f45f32c34349b46332c3ea45f3ea32c3ef5063ef32c32c4f34f332c32f5064f432c3ef4f33ef32c32f3e83e832c3ef4583ef32c3ef3e83ef32c32c45845932c3ef46b3ef32c32c45f45f32c32f46b46032c3ef45f3ef32c32c3ea3ea32c3ef4fd3ef32c3ef3ea3ef32c32c4fd4fe⟩,
⟨98,4,[w 132,w 33,w 425,w 28,w 34],hints 0x54457d5585444dc57d5b34dc4dc5445554dc5b357d5b857d5605445565444b24b24de57d5984de4de54454c4de58b4de4de4df4c64c6⟩,
⟨98,3,[w 132,w 33,w 28,w 399],hints 0x5444dc5554dc4b24dc5b84b24b25445604b24c74de4de4dc4de54454c4de4de4b24c74b2⟩,
⟨98,4,[w 398,w 132,w 33,w 28,w 34],hints 0x54457d5585444b257d5b34b24b25445604b24de57d5984de4de54454c4de4de4b24c74b24dc57d1a64dc4dc5445554dc5b84b24de4c74de4dc⟩,
⟨98,4,[w 132,w 33,w 28,w 34,w 397],hints 0x57d4dc5444dc5554dc5445b35585444b24dc5b84b24b25b85b84b24b25445564b24c74de4de58b5784de4de5445554de4de4b24f14b2⟩,
⟨98,3,[w 132,w 395,w 28,w 34],hints 0x54457d5cd5444b257d5b84b24b25445564b24c657d5984c64c654454c4c658b4b24c64b2⟩,
⟨98,4,[w 394,w 132,w 33,w 28,w 34],hints 0x54457d5cd5444b257d5b84b24b25445564b24de57d58b4de4de5445554de4de4b24f14b25b34dc4dc5445554dc4dc4b21a94b24de4c74de4dc⟩,
⟨98,5,[w 132,w 33,w 32,w 28,w 34],hints 0x54432e5445cd57d57d5cd32e55854457d5444dc5b34dc1aa57d57d1a85b35b34dc57d4dc4dc5554dc32e54454432e5555554dc5444dc4b25b34b25b857d57d5b85b35b84b257d4b24b25604b232e54454432e5605564b25444b24b21a74b25b84dc4dc5b81a55b84b24dc4b24de5b34de5ac57d57d5ac5b35ac4de57d4de4de5554de32e54454432e5555554de5444de32e32e4c74de4dc4de4de5b84de4f14b24b24f15b84f14de4b24b2⟩,
⟨98,5,[w 31,w 585,w 33,w 32,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc4b157d5b34b14b15445604b14b14dc4b35b357d5b357d5605445605444b44dc5b84b14de57d5774de4de5445414de4dc4de4de58b4c44b14b24b24de4f14f14de⟩,
⟨98,5,[w 31,w 33,w 32,w 425,w 28,w 34],hints 0x54457d5585445b357d5b357d5555445555444b457d5984b44b454454c4b44dc4dc5b357d5b857d5605445565444b14b14b45b84b34de57d5774de4de5445414de3564de4de32e1a54de4de4c74de4f14df4de⟩,
⟨98,4,[w 31,w 33,w 32,w 599,w 34],hints 0x54457d5585444dc57d5784dc4dc5444b44dc5b357d5b857d4b14b15565444ee4dc5b84dc4de57d5774de4de5445414de4dc4de4de58b4de4f14df4de⟩,
⟨98,4,[w 31,w 33,w 32,w 28,w 598],hints 0x54457d5585444dc57d4b44dc4dc5445424dc4b14b15b857d5605445565444ee4dc59c4dc4de57d5774de4de5445414de4dc4de4de58b4de4f14df4de⟩,
⟨98,4,[w 31,w 33,w 32,w 895,w 28],hints 0x57d5445585444dc5445424dc4dc57d5784dc4b15445564b14b157d5b84b14b14dc4b34b14de5445414de4de57d5774de4dc4de4de4c74c44b14b24b2⟩,
⟨98,5,[w 646,w 31,w 33,w 32,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc5b357d5b857d5605445565444ee5b84dc4de57d5774de4de5445414de4dc4de4de58b4de4f14df4de1b057d1af57d32e5441ae5444b44dc4b14b132e4de3564de⟩,
⟨98,4,[w 31,w 33,w 32,w 28,w 399],hints 0x5445555555444dc4dc5784b44b454454c4b44b157d5b84b14b15445604b14b14ee4b44b14f14de4de4f14de5445414de1a64de4de4c74c44b14b24b2⟩,
⟨98,3,[w 31,w 33,w 32,w 597],hints 0x4dc5445424dc4b15445564b14b14dc4b34b14de5445414de4dc4de4de4c74c44b14b24b2⟩,
⟨98,4,[w 31,w 33,w 596,w 32,w 28],hints 0x4dc5445424dc57d5441b354457d4dc5784dc4b15445564b14b14dc4b34b14b157d5b34b14de5445414de4dc4de4de4c74de57d5774de4c44b14b24b2⟩,
⟨98,5,[w 398,w 31,w 33,w 32,w 28,w 34],hints 0x54457d5585444b457d5984b44b454454c4b44b157d5b34b14b15445604b14ee4b44b14de57d5774de4de5445414de1a74de4de4c74c44b14b24b21b457d1b257d5555445555444dc4dc5b84b14de4f14de4f1⟩,
⟨98,3,[w 444,w 32,w 28,w 168],hints 0x5444b15564b14dc4b14b34b14dc5445424dc4c44b14b24b24de5445414de4dc4de4de4c7⟩,
⟨98,4,[w 33,w 444,w 32,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc4de57d5774de4de5445414de4dc4de4de4c74b157d1b64b14b15445564b14b14dc4b34b14b14c44b24b2⟩,
⟨98,4,[w 31,w 33,w 639,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc4b157d5984b14b15445564b14b14dc4b34b14de57d5774de4de5445414de4dc4de4de4c74c44b14b24b2⟩,
⟨98,3,[w 295,w 31,w 28,w 168],hints 0x5444b15564b14c44b14b24b24de5445414de4dc4b14b34b14dc5445424dc4de4dc4de4c7⟩,
⟨98,4,[w 295,w 31,w 33,w 28,w 34],hints 0x54457d5585444b157d1b94b14b15445564b14de57d5774de4de5445414de4c44b14b24b24dc57d5784dc4dc5445424dc4dc4b14b34b14de4dc4de4c7⟩,
⟨98,3,[w 31,w 32,w 312,w 168],hints 0x5444b15564b14dc4b14b34b14dc5445424dc4c44b14b24b24de5445414de4dc4de4de4c7⟩,
⟨98,4,[w 31,w 33,w 32,w 312,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc4b157d1bb4b14b15445564b14b14dc4b34b14de57d5774de4de5445414de4dc4de4de4c74c44b14b24b2⟩,
⟨98,4,[w 31,w 406,w 32,w 28,w 168],hints 0x5444b15564b14dc4b14b34b14dc5445424dc59a4b15b85441bb5441b94dc5984dc4c44b14b24b24de5445414de4dc4de4de4c74de5b81b64de⟩,
⟨98,5,[w 31,w 406,w 33,w 32,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc4b157d1bd4b15445564b14b14dc4b34b15b357d32e5441bc5441ba4dc1b84dc5b84b14de57d5774de4de5445414de4dc4de4de4c74c44b14b24b24de32e1b74de⟩,
⟨98,5,[w 31,w 33,w 32,w 28,w 34,w 168],hints 0x57d57d5445605605445445b35cd5444dc4b44b44dc4dc57e5984dc4dc5445424dc4b14b15b35b81bd5605445605444b44dc4b44dc4de4f14f14de4de5ac5ac4de4de5445414de4dc4de4de4c74de4f14f14de⟩,
⟨98,5,[w 567,w 31,w 33,w 32,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc59a5b857d5605445605444b44dc4b44dc4de57d5774de4de5445414de4dc4de4de4c74de4f14f14de5b357d5605445605444b44dc4b44dc4b14b14f14de4f14de⟩
]
def nb14 : Array Node := #[
⟨98,5,[w 593,w 31,w 33,w 32,w 28,w 34],hints 0x5445b35cd5444dc57e5984dc4dc5445424dc59a5b34b14b15445564b14b14dc4b34b14de5ac5ac4de4de5445414de4dc4de4de4c74c44b14b24b257d57d5cd5445cd54457e4dc57e4dc5b84b15ac4de5ac4de⟩,
⟨98,5,[w 31,w 33,w 588,w 32,w 28,w 34],hints 0x54457d5cd5444dc57d5784dc5445424dc5b357d5cd5445cd54457e4dc4b157d5b84b14b15445564b14b14dc4b34b14b15b85b84b14de57d5774de4de5445414de4dc4de4de4c74de5ac5ac4de4c44b14b24b2⟩,
⟨98,5,[w 31,w 33,w 32,w 28,w 34,w 397],hints 0x57d57d5445555555445445b35585444dc4dc5b357e5785555445555444b15b85b84b14b15b85b84b14b15445564b14b157e59c4b13564de4de32e4de5ac4e34de4de5445414de1a84de4de58b4c44b14b24b2⟩,
⟨98,4,[w 31,w 395,w 32,w 28,w 34],hints 0x54457d5cd5444b357d5984b34b354454c4b34b157d5b84b14b15445564b14b14dc4b34b14de57d5774de4de5445414de1a94b34c64c64c44b14b24b2⟩,
⟨98,3,[w 31,w 32,w 586,w 34],hints 0x4b157d5624b14dc57d5794dc4dc4b14b34b14de57d5774de4c44b14b24b24dc4de4de58b⟩,
⟨98,4,[w 31,w 797,w 32,w 28,w 34],hints 0x54457d5625444dc57d5794dc4dc5445434dc4b157d5b84b14b15441c54b14b14dc4b34b14de57d5774de4de5445414de4dc4de4de58b4c44b14b24b2⟩,
⟨98,5,[w 394,w 31,w 33,w 32,w 28,w 34],hints 0x54457d5cd5445aa57e57d5555445555444b157d5b84b14b15445564b14b157e59c4b14de57d5774de4de5445414de1aa4de4de58b4c44b14b24b25b357d5555445555444dc4dc1c64b11c44b14de5ac4de5ac⟩,
⟨98,4,[w 31,w 499,w 32,w 28,w 34],hints 0x5445b35585444dc5aa5794dc4dc5445424dc4b157d5b84b14b15445564b14b14dc4b34b14de5ac4e34de4de5445414de4dc4de4de4c74c44b14b24b2⟩,
⟨98,4,[w 31,w 600,w 32,w 28,w 34],hints 0x54457d5585444dc57d5784dc4dc5445424dc4b157d5b84b14b15445564b14b14dc4b34b14de57d5774de4de5445414de4dc4de4de4c74c44b14b24b2⟩,
⟨98,4,[w 31,w 33,w 32,w 582,w 34],hints 0x54457d5585444dc5aa5b34dc4dc5445424dc4b15b85b84b14b15445564b14b14dc4b34b14de5ac4e34de4de5445414de4dc4de4de4c74c44b14b24b2⟩,
⟨98,5,[w 636,w 31,w 33,w 32,w 28,w 34],hints 0x5445b35585445aa5b34dc4dc5445424dc4b15b85b84b14b15445564b14b14dc4b34b14de5ac4e34de4de5445414de4dc4de4de4c74c44b14b24b257d57d32e5441ca54457e4dc1c94b11c84b132e4de3564de⟩,
⟨98,6,[w 31,w 33,w 32,w 28,w 34],hints 0x32e54432e54432e5cd57d57d32e5cd32e55832e54457d5441cb4dc5b34dc1c757e57d57d1c357e5b35781c24dc57d4dc32e4dc5554dc32e32e54454432e32e55554232e4dc5444dc1c14b15b34b11c05b857d57d1bf5b85b35b81be4b157d4b132e4b15604b132e32e54454432e32e56055632e4b15444b11b54b14b44b11b15b84dc4dc1ad5b84b44b31ac4b14dc4b132e4de5854de32e5ac57d57d32e5ac58557732e4de57d4de32e4de5484de32e32e54454432e32e54854132e4de5444de32e1ab4dc4dc32e4de4b44de32e4de4dc4de32e32e4b44c732e4de4c44c432e4f14b14b132e4f14c44b232e4de4b14b2⟩,
⟨99,6,[w 287,w 355,w 271,w 300,w 266],hints 0x3363ae5be3ae3365b14a04a03365b15be3cd3363ae4a03ae33648b51e48b3365274a04a033652751e4a733648b4a048b33652748548d33648b3ae3ae33648b4853b83365273ae3b83363364a04a03364af51e4af3364af4a04af33633651e5203454af3f73f73455c23ae3ae3455c23f73af3454af3ae3af3364af49b49b33633648b48b33633649b48c3364af48b48c3363ca4a03ca3364b151e4b13364b14a04b13363ca51e3ca3574b13ae3cb3573ca4853cb3573ca3ae3ca3574b14854863363ca5363ca33633648b48b3363365365293363ca48b3ca3453ca4af3ca34540a5c240a34540a4af3cc3453ca5c23ca⟩,
⟨100,4,[w 420,w 52,w 152,w 48,w 53],hints 0x3a44d93f03a44ad4b04b03a44dc3a43ca4b24b23ca3da3a43a53a53ca4b24b23ca3a63f54de3a63c93a63a64b04ff3a63a64b23ca3a6⟩,
⟨100,5,[w 420,w 52,w 81,w 48,w 53],hints 0x3a13d03a14d94ad4ad4d93d03a83a14ad3a13334ad4ad4b03d04b04b04ad4b01ce3d040e4b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4ad3ca4b24fb4b24b24ad4b23ca4fb3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a63d03a64de4ad4ad4de3d04de3a64ad3a63333333c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a6⟩,
⟨100,5,[w 51,w 808,w 52,w 81,w 48,w 53],hints 0x3a14ac3a93a14ac4af4af40e3ea3a13a43a44ac4b14b14fb4b13a13a24af4b14b14ff3d04ac3d04ac3c43a15164af5164af3ca3ca3a64ac4ad3a63a13a63a64fe3a63ef3a73a63a64b14b23a63a64f14f13a6⟩,
⟨100,4,[w 51,w 52,w 604,w 48,w 53],hints 0x3a44ac3a93a44ac4af4af40e3ea3a43c83a43ca4fb4ac3ca3c63a43a23a43ca40a3cc3ca3a64ac4ad3a63a43a63a63c53a63ef3a73a63a63ca4df3a6⟩,
⟨100,4,[w 51,w 52,w 81,w 48,w 562],hints 0x3a14ac3cd3a14ac4af4af40e3ea3a13a43a43ca4b14ac3ca3c43a13a23a23ca40a3cc3ca3a64ac4ad3a63a13a63a63c53a63ef3a73a63a63ca4df3a6⟩,
⟨100,5,[w 51,w 52,w 81,w 48,w 724,w 53],hints 0x4ac3394ac1d23c44ac3cd3c43a13a14ac4af4af40e3814af4af1d14083c43c83c83ca4fb4ac3ca4b13ca3c43ca3a23ca40a3cc3ca3a64ac4ad3a63353a63a63333d83a63a63c53a63ef3a73a63a63ca4df3a6⟩,
⟨100,5,[w 633,w 51,w 52,w 81,w 48,w 53],hints 0x3a14ac3a93a14ac4af4af40e3ea3a13a43a43ca4fb4ac3ca3c23ca3a13ca40a3cc3ca3a64ac4ad3a63a13a63a64fe3a63ef3a73a63a63ca4df3a64ac3d04ac3d03c43a14af4ff4af4ff4b13ca3333a63353a6⟩,
⟨100,5,[w 889,w 51,w 52,w 81,w 48,w 53],hints 0x3c44ac3cd3c44ac4af4af40e4083c43c83c84ac4b14b14fb3c23c44b14af4b14b14ff3a64ac4ad3a63d83a63a63c53a63ef3a73a63a64b14b23a64fb4ac4fb4ac3a13a14ff4af4ff4af3ca3ca3a64f13a64f1⟩,
⟨100,4,[w 51,w 456,w 52,w 152,w 48],hints 0x4af3a43f43a43c83a43a53a53ca4ff4af3ca4ed3a440c3a44af4ac4af40e4b13ca3a43a63a63c93a64af4b03a63a63ca4f13a63a640e41d3a6⟩,
⟨100,5,[w 51,w 456,w 52,w 81,w 48,w 53],hints 0x3a14d93a93a14fb4af4af1d63ea3a13a43a43ca4fb3cf3c43a13a23a23ca40a3cc3ca4ac4ac4ed3a14ed3a14af4ff4af4ff4b13ca3a64de3ac3a63a13a63a63c53a63ef3a73a63a63ca4f13a63a64f14f13a6⟩,
⟨100,5,[w 757,w 51,w 52,w 81,w 48,w 53],hints 0x3a14ac3cd3a14ac4af4af40e3ea3a13a43a44ab4ac3ca3c43a13a23a23ca40a3cc3ca3a64ac4ad3a63a13a63a63c53a63ef3a73a63a63ca4f13a64fb4ac4d93a14d93a14ff4af4ff4af4b13ca4de3a64de3a6⟩,
⟨100,4,[w 52,w 152,w 502,w 48,w 53],hints 0x3a44d93f13a43a64de3f53a63a43a63a63c94ad4b04b03a44dc3a44af3a63ca4b24b23ca3c83a43a53a53ca3a64b23a63ca4b24b23ca⟩,
⟨100,3,[w 408,w 51,w 152,w 48],hints 0x4af3a43f43a43a43a63a63c93a64af4b03a63c83a43a53a53ca4b14b13ca3ca3a64b23a6⟩,
⟨100,4,[w 51,w 52,w 152,w 415,w 48],hints 0x4d93a44af3a43f43a44af40e4ff4af3c83a43a53a53ca1da40d3ca3ca4b14b13ca3a43a63a63c93a64de3f53a63a64af4b03a63a63ca4b23a6⟩,
⟨100,5,[w 51,w 52,w 152,w 48,w 53],hints 0x3a440e3a44d93394d94d940e3f13a41db3a43333334ac4af40e4af4af4fd4af4ff3a43a44ff4fd4dc4af3a43a43ca40e3ca4b13394b14b140e4b13ca1d63ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a63333a64de40e4de4de3333f53a640e3a61ce3a43a43a63c83a63a63a43a63333c83c93a64c23a63334af4af1d94c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨100,4,[w 51,w 81,w 48,w 626,w 53],hints 0x3ca4b14b13ca3a14ac3a93a13a13c43a23a24ac4af4af40d40a3ca3cc3ca3ea3a13a43a43a64ac4ad3a63a63ca4b23a63a13a63a63c53a63ef3a73a6⟩,
⟨100,4,[w 408,w 51,w 81,w 48,w 53],hints 0x3a14ac3a93a14ac4af4af1da3ea3a13a43a43a64ac4ad3a63a13a63a63c53a63ef3a73a63ca4b14b13ca3c43a13a23a23ca40a3cc3ca3ca3a64b23a6⟩,
⟨100,5,[w 51,w 52,w 81,w 415,w 48,w 53],hints 0x3a14ac3a93d04ac4d93a14ac4af4af1db3ea3a13a43a44af4ff4ff4af3ca4b14b13ca3c43a13a23a23ca1de1dd3ca3ca40a3cc3ca3a64ac4ad3a63a13a63a63c53a64de4de3a63a63ef3a73a63a63ca4b23a6⟩,
⟨100,5,[w 686,w 51,w 52,w 81,w 48,w 53],hints 0x4d63d03a14fb4af4af40e3ea3a13a43a43ca4b14b13ca3c43a13a23a23ca40a3cc3ca3a64de3ac3a63a13a63a63c53a63ef3a73a63a63ca4b23a64ac4ac4d93a14af4ff4af4ff4b13ca4b13ca3333a63353a6⟩
]
def nb15 : Array Node := #[
⟨100,6,[w 51,w 52,w 81,w 48,w 53],hints 0x1e03a13d03a13394d94ac4ac3394d93d03a91df3a14ac3a13333334ac4ac3334af3d04af3334af4ac4af3331dc3d040e3334af3ea3ea3334ff3a13a13824ff3ea3a43824af3a13a41d83ca4ac3ca3394b14fb4b13394b14ac4b11d73ca4fb3ca1d54b13c43c41d43ca3a13a11d33ca3c43a21d04b13a13a23333ca4af3ca33340a4ff40a38140a4af3cc3813ca4ff3ca3333a64c03a63334de4ac4ac3334de4c04ad3333a64ac3a63331cf3a13a13333a63c43a63333a63a13a63333333c43c53833a64c23a63833ef4af3ef3333ef4c23a73333a64af3a63333a64c43a63334f13ca3ca3334f14c44b23333a63ca3a6⟩,
⟨101,4,[w 104,w 54,w 49,w 519,w 128],hints 0x47a4e64ea47a3fb4e640e3fb3fb47c4034034084ed4ed40840847a53840840b40b4084784e64f14f153548247a47b47b4123fb3fc3fc418408409409⟩,
⟨101,5,[w 104,w 54,w 156,w 414,w 49,w 128],hints 0x3fb4e640e5904e65943fb47a4e64ea47a47c3fb40340347a3421e247a4084ed4ed40840b40b40847840834137040840847a5384084e64f14f15354123fb3fc3fc4f13413424f148247a47b47b418408409409⟩,
⟨101,4,[w 664,w 104,w 54,w 49,w 128],hints 0x47c53940e47c4084ed4ed40849d40840847c53a4f14f153948347c47347c41840840940947a4ea53647a40340347a47c40853840847a47b47b48247a⟩,
⟨101,5,[w 104,w 54,w 156,w 49,w 128,w 566],hints 0x4e64e63fb3fb59059440e1e447a47a34247a53653647a53647a47a5363544084083414084ed4ed4084ed4084084ed40847a5384083414f14f135459f4f14f15914f15945954f148247a47b47b418408409409⟩,
⟨101,5,[w 412,w 104,w 54,w 156,w 49,w 128],hints 0x59b5944e647a4e64ea47a53647a47a5364084ed4ed4084ed4084084ed40847a5384084e64f14f15354f15945954f148247a47b47b4184084094095904e63fb3fb47a53647a5364084ed4084ed3474f13414f1⟩,
⟨101,5,[w 905,w 104,w 54,w 156,w 49,w 128],hints 0x59b5903fb47a53653647a47c3fb4034034084ed4ed40840b40b40847840847a53840859f4f14f15914123fb3fc3fc48247a47b47b4184084094094e64e65943fb53647a53647a4ed4084ed4084f13424f1341⟩,
⟨101,6,[w 104,w 54,w 156,w 49,w 128],hints 0x1e73fb5903fb1e65944e64e61e559459040e1e33fb4e63fb34247a53447a3425364e64e63425365344ea34247a4e647a34253647247c34247a3fb3fb34247a4724033425363fb4033554084e64083414ed5344ed3554ed4e64ed3414085344083554ed3fb40b34140847240b3544083fb4083414ed47247834240856040834134247a47a34234256053834140847a4083423424e64e63424f15344f13414f14e64f13413415345353424f14124123423553fb3fb3423424123fc3424f13fb3fc3424f148248234234247a47a34234248247b3424f147a47b3413414184183424f14084083424f1418409341341408409⟩,
⟨102,4,[w 92,w 113,w 82,w 740,w 86],hints 0x4064ec4ec4063fb4e640e3fb40b40b40645c45f4e64ea45f45f40652d4064643fb4034034e64f14f151f4174064074074123fb3fc3fc46b45f460460⟩,
⟨102,4,[w 92,w 54,w 82,w 619,w 86],hints 0x45f4e64ea45f3fb4e640e3fb3fb4644034034064ec4ec40640645f52d40640b40b40645c4e64f14f151f46b45f4604604123fb3fc3fc417406407407⟩,
⟨102,5,[w 92,w 54,w 113,w 617,w 82,w 86],hints 0x3fb4e640e56e4e65743fb45f4e64ea45f4643fb40340345f33b1ea45f4064ec4ec40640b40b40645c4063401e940640645f52d4064e64f14f151f4123fb3fc3fc4f134033b4f146b45f460460417406407407⟩,
⟨102,4,[w 728,w 92,w 113,w 82,w 86],hints 0x40b4e640e40b45f4e64ea45f49d40b40340b4f04f14f155d41a40b3fc40b46b45f4604604064ec4ec40645c40b40640b40652d45f406407407417406⟩,
⟨102,4,[w 855,w 92,w 54,w 82,w 86],hints 0x46452f40e4644064ec4ec40649d4064064645334f14f152f46e46445746441740640740745f4ea52745f40340345f46440652d40645f46046046b45f⟩,
⟨102,5,[w 92,w 54,w 113,w 82,w 86,w 615],hints 0x4e64e63fb3fb56e57440e1ed45f45f33b45f52752745f52745f45f5271ec4064063404064ec4ec4064ec4064064ec40645f52d40633b4f14f13515804f14f156f4f15745754f146b45f460460417406407407⟩,
⟨102,5,[w 616,w 92,w 54,w 113,w 82,w 86],hints 0x57d5744e645f4e64ea45f52745f45f5274064ec4ec4064ec4064064ec40645f52d4064e64f14f151f4f15745754f146b45f46046041740640740756e4e63fb3fb45f52745f5274064ec4064ec3514f133b4f1⟩,
⟨102,5,[w 926,w 92,w 54,w 113,w 82,w 86],hints 0x57d56e3fb45f52752745f4643fb4034034064ec4ec40640b40b40645c40645f52d4065804f14f156f4123fb3fc3fc46b45f4604604174064074074e64e65743fb52745f52745f4ec4064ec4064f133b4f1340⟩,
⟨102,6,[w 92,w 54,w 113,w 82,w 86],hints 0x1f03fb56e3fb1ef5744e64e61ee57456e40e1eb3fb4e63fb33b45f51e45f33b5274e64e633b52751e4ea33b45f4e645f33b52745646433b45f3fb3fb33b45f45640333b5273fb4033514064e64063404ec51e4ec3514ec4e64ec34040651e4063514ec3fb40b34040645640b3514063fb4063404ec45645c33b40656040633b33b45f45f33b33b56052d33b40645f40633b33b4e64e633b4f151e4f133b4f14e64f133b34051e51f33b4f141241233b3513fb3fb33b33b4123fc33b4f13fb3fc33b4f146b46b33b33b45f45f33b33b46b46033b4f145f46033b33b41741733b4f140640633b4f141740733b340406407⟩,
⟨103,4,[w 93,w 112,w 49,w 674,w 95],hints 0x4084d94d94083f94ce40d3f940b40b40847747a4ce4d347a47a40852c40847c3f94014014ce4de4de51f4184084094094113f93fa3fa48247a47b47b⟩,
⟨103,4,[w 93,w 115,w 49,w 841,w 95],hints 0x47a4ce4d347a3f94ce40d3f93f947c4014014084d94d940840847a52c40840b40b4084774ce4de4de51f48247a47b47b4113f93fa3fa418408409409⟩,
⟨103,5,[w 93,w 115,w 112,w 414,w 49,w 95],hints 0x3f94ce40d5904ce5923f947a4ce4d347a47c3f940140147a3371f347a4084d94d940840b40b4084774083461f240840847a52c4084ce4de4de51f4113f93fa3fa4de3463374de48247a47b47b418408409409⟩,
⟨103,4,[w 943,w 93,w 112,w 49,w 95],hints 0x40b4ce40d40b47a4ce4d347a49d40b40140b4dd4de4de55141a40b3fa40b48247a47b47b4084d94d940847740b40840b40852c47a408409409418408⟩,
⟨103,4,[w 623,w 93,w 115,w 49,w 95],hints 0x47c52f40d47c4084d94d940849d40840847c5334de4de52f48347c47147c41840840940947a4d352747a40140147a47c40852c40847a47b47b48247a⟩,
⟨103,5,[w 93,w 115,w 112,w 49,w 95,w 625],hints 0x4ce4ce3f93f959059240d1f647a47a33747a52752747a52747a47a5271f54084083464084d94d94084d94084084d940847a52c4083374de4de34659f4de4de5914de5925934de48247a47b47b418408409409⟩,
⟨103,5,[w 412,w 93,w 115,w 112,w 49,w 95],hints 0x59b5924ce47a4ce4d347a52747a47a5274084d94d94084d94084084d940847a52c4084ce4de4de51f4de5925934de48247a47b47b4184084094095904ce3f93f947a52747a5274084d94084d93464de3374de⟩,
⟨103,5,[w 628,w 93,w 115,w 112,w 49,w 95],hints 0x59b5903f947a52752747a47c3f94014014084d94d940840b40b40847740847a52c40859f4de4de5914113f93fa3fa48247a47b47b4184084094094ce4ce5923f952747a52747a4d94084d94084de3374de346⟩,
⟨103,6,[w 93,w 115,w 112,w 49,w 95],hints 0x1f93f95903f91f85924ce4ce1f759259040d1f43f94ce3f933747a51e47a3375274ce4ce33752751e4d333747a4ce47a33752747047c33747a3f93f933747a4704013375273f94013464084ce4083464d951e4d93464d94ce4d934640851e4083464d93f940b34640847040b3464083f94083464d947047733740855540833733747a47a33733755552c33740847a4083373374ce4ce3374de51e4de3374de4ce4de33734651e51f3374de4114113373463f93f93373374113fa3374de3f93fa3374de48248233733747a47a33733748247b3374de47a47b3373374184183374de4084083374de418409337346408409⟩,
⟨104,6,[w 249,w 76,w 59,w 222,w 67,w 83,w 71],hints 0x56f4a14ad4ad4d84a14a54a54d95774e05be4a15be4a13973973a13a14a14b04b04d14b057b4c94b04b04d94dc4b04b05c25c24b03ca4b24b23ca4b23ca3ca4b24b23ca3ca4b24b23ca3ca4b23ca40a3cc3ca3a64a14de3a64de3a63a64de4fe3a64de3a63a64de3a63a73ef3a63a64b23ca3a6⟩,
⟨104,6,[w 230,w 249,w 76,w 59,w 67,w 83,w 71],hints 0x56f4a14ad4ad3a14a14ce3a13a03a15774a14b04b04d14b057b4c94b03ea3a13a43a43ca4b24b23ca4b23ca3ca4b23d83a13a23a23ca40a3cc3ca3a64a14de3a64de3a63a64de3c53a63a63a73ef3a63a64b23ca3a64ce4a14ce4a13973974d93a14ff4b04ff4b03433ca3423ca4de3a64de3a6⟩,
⟨104,7,[w 249,w 76,w 59,w 67,w 83,w 71],hints 0x37639756f3973765774a14a137657756f4ad3763974a13973763a14ce3a13764d94a14a13764d94ce4a53763a14a13a137c4d93973a01fc3a15773a137c3a13973a11fb4d95774d93763764a14a13764b04ce4b03764b04a14b03763764ce4d13774b03e83e837757b39739737757b3e839a3774b039739a3774b03ea3ea3774ff3a13a13774ff3ea3a43774b03a13a43763ca4a13ca3764b24ce4b23764b24a14b23763ca4ce3ca3424b23b23b23433ca3973973423ca3b23983434b23973983424b23d83d837c3ca3a13a137c3ca3d83a23434b23a13a23773ca4b03ca37740a4ff40a37740a4b03cc3773ca4ff3ca3763a64f33a63764de4a14a13764de4f34de3763a64a13a63434de3b23b35d53a63973a63433a63b23a63424de3973973763763763c53763a63a13a63773a64ff3a63773ef4b03a73773ef4ff3ef3773a64b03a63423a63ca3a63424f14b24b23424f13ca3ca6793a64b23a6⟩,
⟨104,6,[w 840,w 84,w 76,w 59,w 67,w 83,w 71],hints 0x56e4a05764a03a14a04a43a13943a13a14ed4a04af4af4d14af57a57a4af3ea3a13a43a43ca4ce4a03ca5963ca3ca5763c43a13a23a23ca40a3cc3ca3a64a04a13a64de3a63a64de3a13a63a63c53a63ef3a73a63a63ca4df3a64a056e4a056e3973974d93a14ed3a14af57a4af57a4b13ca72a3ca4de3a64de3a6⟩,
⟨104,7,[w 84,w 76,w 59,w 67,w 642,w 83,w 71],hints 0x39756e3975764a04a057656e4ac3974a03976144a04a037656e56e3764a04a061456e56e37c3973971fe57657637c3973973395765763c44ce3c44ed4a04a04ed4ce4a43c44a03c44ed3973973c45763c43c43973974ed5764ed37c6483a13c43763a16144a04a04af4ce4af4af4a04af6144ce4d14af3e83e857a39739757a3e839a4af39739a57a37757a4af60f4af4af3774af57a60f57a4af4084084ff3c43c44ff4083c84af3c43c83ca4a03ca5b84ce4ce5b84a04a03ca4ce3ca3423b23b23ca3973973ca3b239834339739837c67a4b13ca3763ca37c3c43c43ca37c3ca37c3803a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de3973973a63b23a63a63973a64de3b23b337c6143783a63763a63a66143a661437637637c3d83d83a63c43a63a63d83a66143c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a66143a64f13ca3ca4f16144df3a63ca3a6⟩,
⟨104,6,[w 84,w 76,w 59,w 222,w 67,w 254,w 71],hints 0x4ac4ce4ac4ce4ce4ac4a44ac4d94ed4ed4d93b24ac3d03b23973973a13a14ac4af4af4d14ff4af4af4ff4af4d94dc4af3ff3b23b63b63ca4ab4ac3ca4b13ca4ed3ca3ca4d93b23ca3983983ca40a3cc3ca3a64ac4ad3a64de3a63a64de4d93a63a64fe3d43a63a63b33a63ef3a73a63a63ca4f13a6⟩
]
def nb16 : Array Node := #[
⟨104,6,[w 230,w 84,w 76,w 59,w 67,w 254,w 71],hints 0x4ac4ce4ac4ce3a14ac3cd3a13943a13a15764ac4af4af4d14ff4af4af4ff3ea3a13a43a43ca4ab4ac3ca4b13ca3c43a13a23a23ca40a3cc3ca3a64ac4ad3a64de3a63a64de3a13a63a63c53a63ef3a73a63a63ca4f13a63b24ac4ce3b23863b23973974d93a13b63b63ff3b23983983b23ca3b33a63d43a6⟩,
⟨104,7,[w 84,w 76,w 59,w 67,w 83,w 254,w 71],hints 0x61a4a04a03764ce4ce3764a04a061a4ce4ce3b256e3b25b34a04a05b356e4ac3b24a03b238064e3973b23863973a14ce3a14d94a04a04d94ce4a43a14a03a14d937c4d93a13863a13a137c3a14d93864d94d93b23b23a12013a13a13b23a14d92004d961a4a04a04af4ce4af4af4a04af61a4ce4d14ff3774ff4af6154af4af3774af4ff6154ff4af3ff3ff57a3b23b257a3ff3b64af3b23b64af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca5b84ce4ce5b84a04a03ca4ce3ca32d6864b13ca3863ca32d3b23b23ca3803ca33938039862c3c43c43ca3a13a13ca3c43a23433a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de61a4de3a63763a63a661a3a64de3764de4de3d43d43a63b23a63a63d43a64de3b23b33423a13a13a63c43a63a63a13a661a3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a661a3a64f13ca3ca4f161a4f13a63ca3a6⟩,
⟨104,7,[w 84,w 76,w 59,w 222,w 67,w 83,w 71],hints 0x5e156e56e5764a04a057656e4ac5e14a04ac5e14ce4ce4d94a04a04d94ce4a45e14a04a44d937c4d933657657633937c4e15e15be5be3764a04a03765be5be5e14a04a069637c39738657639765e3363a13864d93a15e14a04a04af4ce4af4af4a04af5e14ce4d14af5764af57a5d357a57a5764b64af5d34af4af4fd4af4ff4d94d94ff4fd4dc4af4d94af4af3774af5c25d35c25c23775c24af5d34af3ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b15e54b13ca5763ca3ca2003ca4b15764b14b14ed4b13ca4d93ca3ca4ed3ca4b14d94b14b13864b13ca3803ca3ca3863ca4b13804b13ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de5854de3a65763a63a65853a64de5764de1fb4d94d93a64fd3a63a64d93a65e14fd4fe4de5e14de3a63763a63a65e13a64de3764de3a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨104,7,[w 84,w 76,w 59,w 67,w 83,w 587,w 71],hints 0x6294ce4ce3764a04a03764ce4ce6294a04a039756e3975b34a04a05b356e3d03974a039737c65e5763973863973a14ce3a15ab4a04a05ab4ce4ce3a14a03a137c6964d93a13863a137c3973973a137c3a133937c4e16294a04a04af4ce4af4af4a04af6294ce4d14af3774af4ff6184ff4ff3774ff4af6184af4af3e83e857a39739757a3e839a4af39739a4af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b13424b13ca3863ca3ca37c3ca4b13864b14b13b23b23ca3973973ca3b23984b13973984b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a637c6293783a63763a63a66293a66293763764de3973973a63b23a63a63973a64de3b23b337c3a13a13a63c43a63a63a13a66293c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨104,7,[w 230,w 84,w 76,w 59,w 67,w 83,w 71],hints 0x65e56e56e5764a04a057656e4ac65e4a04ac3a14ce3a15ab4a04a05ab4ce4ce3a14a03a133637c3943a137c3a133657657665e4a04a04af4ce4af4af4a04af65e4ce4d14af5764af57a64c57a57a5764b64af64c4af4af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b16624b13ca5763ca3ca2013ca4b15764b14b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de5854de3a65763a63a65853a64de5764de1fc3a13a13a63c43a63a63a13a665e3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a665e4ce4ce3764a04a03764ce4ce65e4a04a062937c3973865763975e13364d93863a13a164c4ff4ff3774af4af3774ff4ff64c4af4af3873363873863ca3ca3863363863873ca3ca3764de4de65e3a63a665e4de4de3763a63a6⟩,
⟨104,7,[w 631,w 84,w 76,w 59,w 67,w 83,w 71],hints 0x39756e3975b34a04a05b356e3d03974a03976964ce4ce4d94a04a04d94ce4a46964a04a433637c39437c3973974d937c4d96964a04a04af4ce4af4af4a04af6964ce4d14af3e83e857a39739757a3e839a4af39739a4af4fd4af4ff4d94d94ff4fd4dc4af4d94af3ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b13b23b23ca3973973ca3b23984b13973984b14ed4b13ca4d93ca3ca4ed3ca4b14d94b13ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de3973973a63b23a63a63973a64de3b23b337c4d94d93a64fd3a63a64d93a66964fd4fe3a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a669656e56e3764a04a037656e56e6964a04a05e137c57638639739762937c3a13864d93a168257a57a3774af4af37757a57a6824af4af38637c3863873ca3ca38737c3873863ca3ca3766963766963a63a669637c3783763a63a6⟩,
⟨104,8,[w 84,w 76,w 59,w 67,w 83,w 71],hints 0x37639756e3973765764a04a037657656e4ac3763974a03973763a14ce3a13764d94a04a03764d94ce4a43763a14a03a12064d93973972053a15763a12043a13973a12034d95764d93763764a04a03764af4ce4af3764af4a04af3763764ce4d13774af3e83e837757a39739737757a3e839a3774af39739a3774af3ea3ea3774ff3a13a13774ff3ea3a43774af3a13a43763ca4a03ca3764b14ce4b13764b14a04b13763ca4ce3ca3874b13b23b23433ca3973972023ca3b23983434b13973983864b13c43c43433ca3a13a11ff3ca3c43a23434b13a13a23773ca4af3ca37740a4ff40a37740a4af3cc3773ca4ff3ca3763a64b83a63764de4a04a03764de4b84a13763a64a03a63764de3973973763a63b23a63763a63973a63764de3b23b33761fd3a13a13763a63c43a63763a63a13a63763763c43c53763a64c23a63763ef4af3ef3763ef4c23a73763a64af3a63763a64c43a63764f13ca3ca3764f14c44b23763a63ca3a6⟩,
⟨105,5,[w 304,w 124,w 11,w 8,w 13,w 20],hints 0x3b058d5913b044e52752744e4523b03ba3ba3c44dc4dc3c43cb3cb3c44463c444e52c3c45914de4de3383d53b03b53b545544e4514513da3c43c93c94d14d15b23b059a3b052744e52744e4dc3c44dc3c44de59a4de599⟩,
⟨105,6,[w 49,w 124,w 11,w 8,w 13,w 20],hints 0x3b05913b05b24d14d15b25913cf3b04d13b044e51e44e5274d14d152751e4d444e4d144e52743e45244e3b03b044e43e3ba5273b03ba3c44d13c44dc51e4dc4dc4d14dc3c451e3c44dc3b03cb3c443e3cb3c43b03c44dc43e4463c45553c471a44e44e71a55552c3c444e3c43304d14d14de51e4de4de4d14de33851e5214de3d53d53383b03b03303d53b54de3b03b54de4544546c644e44e71a45444f4de44e44f3303d83d84de3c43c44de3d83c53323c43c520859159159a4d14d159a59159a3384d14d171e3303fe59a3b03b059a47b47b71a44e44e6c647b45559a44e44e59a4094093323c43c43324093da59a3c43c433033859959a4de4de⟩,
⟨105,5,[w 164,w 124,w 11,w 8,w 13,w 20],hints 0x58d4d15974d144e4d14d444e52744e44e5273c44dc4dc3c44dc3c43c44dc3c444e52c3c44d14de4de5214de5925974de45544e4514513da3c43c93c981e4d159a4d13b03b044e52744e5273c44dc3c44dc32d4de59a4de⟩,
⟨105,5,[w 47,w 45,w 124,w 11,w 8,w 13],hints 0x4523b03ba3ba3cb3cb3c44463c444e52c3c43d53b03b53b545544e4514513da3c43c93c958d3b059a3b054144e53244e4fe3c44dc3c44ff4de3cf3b04d144e4d444e4d93c44d93c44de4d14de5214d14f481e4d1⟩,
⟨105,6,[w 45,w 124,w 11,w 8,w 13,w 20],hints 0x3b020b3b05974d14d159732d3cf3b04d13b044e51e44e5274d14d152751e4d444e4d144e52743e45244e3b03b044e43e3ba5273b03ba3c44d13c44d951e4d94d94d14d93c451e3c44d93b03cb3c443e3cb3c43b03c44d943e4463c45553c471c44e44e71c55552c3c444e3c432d4d14d14de51e4de4de4d14de32d51e5214de3d53d53383b03b03303d53b54de3b03b54de4554556cd44e44e71c4554514de44e4513303da3da4de3c43c44de3da3c93323c43c97203304f459a4d14d120a59759759a3b03b059a59759a3383b03b059a54154171c44e44e6cd54153259a44e44e59a4fe4fe3323c43c43324fe4dc59a3c43c432d32d4ff59a4de4de⟩,
⟨105,5,[w 25,w 11,w 8,w 13,w 777,w 20],hints 0x51f4de3b14ce5b23b13b14de5b23b144f4ce4d344f44f4de52744f4523b13bb3bb3c54dd4d93c53c55b74de3c53cb3cb3c54473c544f52c3c54f44ce4d14d132d4de4ff4de3fe3b13b53b547b44f4514514093c53c93c9⟩,
⟨105,6,[w 589,w 25,w 11,w 8,w 13,w 20],hints 0x3b05913b05b24ce4ce5b25913e03b04ce3b044f51e44f5274ce4ce52751e4d344f4ce44f52743e45244f3b03b044f43e3ba5273b03ba3c54ce3c54d951e4d94d94ce4d93c551e3c54d93b03cb3c543e3cb3c53b03c54d943e4463c55553c57f744f44f7f755552c3c544f3c53304f44f459a4ce4ce59a4f44d13384ce4d13303303f959a3b03b059a33059a3383b03b059a47b47b7f744f44f7f747b45159a44f45159a4094093323c53c53304093c959a3c53c920d4ce4ce4de51e4de4de4ce4de33851e51f75d3303b14de3b03b14de5314de7f744f44f7f75315284de44f44f3324d94d94de3c53c54de4d94de3323c53c54de3384de7f959a4ff7503307504de59a4de⟩,
⟨105,5,[w 25,w 11,w 8,w 13,w 913,w 20],hints 0x4ce4de4de51f59151f59751f3b13b144f52f52744f52744f44f4de52744f44f5273c54d94d93c54de3c53c53324d93c53c54d93c544f52c3c559151f5215214ff4de59a4de59759a59a33847b44f4514514093c53c93c9⟩,
⟨105,5,[w 47,w 25,w 281,w 11,w 8,w 13],hints 0x4523b13bb3bb3cb3cb3c54473c544f52c3c54de3b15913b14de44f52844f4d93c54de3c53fe3b13b53b547b44f4514514093c53c93c94ff4de59a4de3e03b152f44f52744f4d93c54d93c54de4ce4de51f51f59a521521⟩,
⟨105,6,[w 25,w 281,w 11,w 8,w 13,w 20],hints 0x3b12103b159751f51f59732d3e03b151f3b144f51f44f52732d52f52751f52744f32d44f52743f45244f3b13b144f43f3bb5273b13bb3c55513c54d951f4d94d95514d93c551f3c54d93b13cb3c543f3cb3c53b13c54d943f4473c55553c56fa44f44f6fa55552c3c544f3c57a03304ce4de51f4de4de5974de3383b13b120f5975974de3b13b14de5314de6fa44f44f6fa5315284de44f44f3324d94d94de3c53c54de4d94de3323c53c532d33033059a51f51f59a32d52132d51f5213303fe3fe59a3b13b159a3fe3b53383b13b559a47b47b6fa44f44f6fa47b45159a44f45159a4094093323c53c53304093c959a3c53c932d7004ff59a4de4de59a74a59a32d4de4de⟩,
⟨105,6,[w 25,w 124,w 11,w 8,w 147,w 13,w 20],hints 0x3b04ce3cf5914ce5973b044e4ce4d344e4523b03ba3ba44e5ca5ca44e3c44d94d93c43cb3cb3c44463c45b65b63c43c444e52c3c44ce4de4de51f3d33b03b13b14de3383304de45444e44f44f3d83c43c53c54f44ce4d14d13fe3b03d53b033059a59a33847b44e45544e4093c43da3c44ff4de⟩,
⟨105,6,[w 47,w 25,w 124,w 11,w 8,w 13,w 20],hints 0x58d5913b044e52752744e4523b03ba3ba3c44d94d93c43cb3cb3c44463c444e52c3c45914de4de2103d33b03b13b145444e44f44f3d83c43c53c559159a59a20b3fe3b03d53b047b44e45544e4093c43da3c44ff4de4ce4ce5973b052744e52744e4d93c44d93c44de3304de33833759a33059a⟩,
⟨105,7,[w 25,w 124,w 11,w 8,w 13,w 20],hints 0x2133b05913b032d5974ce4ce32d5975913cf2123b04ce3b061344e51e44e6135274ce4ce61352751e4d361344e4ce44e61352743e45261344e3b03b061344e43e3ba6135273b03ba3323c44ce3c432d4d951e4d932d4d94ce4d93323c451e3c43324d93b03cb3323c443e3cb3323c43b03c43324d943e4466133c45553c461361344e44e61361355552c6133c444e3c43303304ce4ce32d4de51e4de32d4de4ce4de33021151e51f3304de3d33d333020e3b03b03303303d33b13304de3b03b16134de45445461361344e44e61361345444f6134de44e44f3303303d83d83304de3c43c43304de3d83c53303323c43c53303304f44f432d59a4ce4ce32d59a4f44d133020c4ce4d13303303fe3fe33059a3b03b033059a3fe3d53302093b03b061359a47b47b61361344e44e61361347b45561359a44e44e33059a4094093303323c43c43303304093da33059a3c43c432d32d6474ff61359a4de4de⟩,
⟨105,5,[w 594,w 11,w 8,w 13,w 241,w 20],hints 0x4f34de4de4d13b04d13e03b03b53b544f4d14d444f52b44f44f4de4903b03ba3ba3c54dd4dc3c54de3c53c54dc3b03c53c54463c544f5553c54f34d14ff4d17e54de3fd3b03b43b447b44f4514514093c53c93c9⟩,
⟨105,4,[w 584,w 11,w 8,w 13,w 20],hints 0x3b44d141c3b44514d14d44514923b43be3be3c94dd4dc3c93b43c93c944a3c94515553c95544de4de4d13b53b53b44de45152b4514de3c94de3c94dc⟩,
⟨105,5,[w 45,w 11,w 8,w 13,w 241,w 20],hints 0x5544de4de4d13b44d141c3b43b53b54514d14d44515284514514de4923b43be3be3c94dd4d93c94de3c93c94d93b43c93c944a3c94515553c94f34d12164de4ff4de4ff3b459a3b44ff45152b45150a3c94dc3c9⟩,
⟨105,5,[w 25,w 11,w 8,w 13,w 832,w 20],hints 0x4f44de3b14ce5b23b13b14de5b23b144f4ce4d344f44f4de55544f4523b13bb3bb3c54dd4d93c53c54fe4de3c53cb3cb3c54473c544f5553c55064ce4d14d13304de4ff4de3fe3b13b53b547b44f4514514093c53c93c9⟩,
⟨105,6,[w 25,w 11,w 8,w 13,w 241,w 20],hints 0x3384f34f44de4ce4de4de4f34de2184ce4ce3b05913b05b24ce4ce5b25913e03b04ce3b03327fb3b13b04de3b144f51f44f5284ce4ce52851f4d344f4ce44f52875f52844f4de44f44f75f44f5284de4de52849049044f3b03b044f4903ba5283b03ba3c54ce3c54d951f4dd4d94ce4d93c551f3c54d94de4de3c57f43c53c54de3c54d97974d94d93b03b03c53323c53c53b03c54d93324463c55553c575f44f44f75f5555553c544f3c53324f34f34ff4ce4ce4ff4f34d12174ce4d13323303304ff4de4de4ff3304ff2154de4de4ff3fd3fd59a3b03b059a3fd3b44ff3b03b44ff47b47b75f44f44f75f47b4514ff44f45159a4094094ff3c53c54ff4093c959a3c53c9⟩,
⟨105,5,[w 25,w 11,w 8,w 13,w 753,w 20],hints 0x4ce4de4de4f45914f45974f43b13b144f4f44f844f55544f44f4de52844f44f5283c54d94d93c54de3c53c54fe4d93c53c54d93c544f5553c54f44ff4ff5544ff4de59a4de4ff59a59a4ff47b44f4514514093c53c93c9⟩,
⟨105,5,[w 47,w 373,w 25,w 11,w 8,w 13],hints 0x4523b13bb3bb3cb3cb3c54473c544f5553c53fe3b13b53b547b44f4514514093c53c93c94de3b15913b14de44f52844f4d93c54de3c54de4ff59a4de3e03b14f444f4f844f4d93c54d93c54ff4f44ff5544de4ce4de4f4⟩,
⟨105,6,[w 373,w 25,w 11,w 8,w 13,w 20],hints 0x3b121b3b15974f44f459732d3e03b14f43b144f55144f5284f44f45285514f844f4f444f52843f45244f3b13b144f43f3bb5283b13bb3c54f43c54d932d4d94d94f44d93c53323c54d93b13cb3c543f3cb3c53b13c54d943f4473c55553c57a644f44f7a65555553c544f3c532d4f44f44ff5514ff4ff4f44ff32d5515544ff3fe3fe59a3b13b159a3fe3b54ff3b13b54ff47b47b7a644f44f7a647b4514ff44f45159a4094094ff3c53c54ff4093c959a3c53c97063324ce4de4f44de4de5974de3383b13b121a5975974de3b13b14de5284de7a644f44f7a65285284de44f44f7954d94d94de3c53c54de4d94de6f73c53c54de59a4de3304ff4ff33059a59a4de4ff4de⟩,
⟨105,5,[w 45,w 602,w 11,w 8,w 13,w 20],hints 0x3b44d140d3b44514d14d44514523b43be3be3da4dd4d93da3b43db3b444b3da4515553da5544de4de4d13b53b53b43d54de4515414513c93c94de3da4f34d14ff3b45973b44ff4515414514fe3da4ff3da59a4de⟩,
⟨105,5,[w 47,w 137,w 45,w 11,w 8,w 13],hints 0x4523b43be3be3b43db3b444b3da4515553da4ff3b459a3b44ff45152b45150a3da4dc3da3b53b53b43d54de4515554513c93c94de59a4ff4de40d3b44d14514d44514dd3da4d93da4d14f34ff4d14de5544de4d1⟩,
⟨105,6,[w 137,w 45,w 11,w 8,w 13,w 20],hints 0x3b421e3b45974d14d159732d40d3b44d13b44515214515284d14d15285214d44514d14515284434524513b43b44514433be5283b43be3da4d13da4d95214dd4d94d14d93da5213da4d93b43b43da4433db3da3b43b44d944344b3da5553da6d34514516d35555553da4513da7c63304f34ff4d14d14ff5974ff59a3b43b459a59759a4ff3b43b44ff5414ff7c44514516d354152b4ff45145159a50a50a4ff3da3da4ff50a4dc59a3da3da32d5535544de4d14de4de5534de32d4d14d14de3b43b53323d53b52173b43b44de3d53d54de5554de6d34514517c45555554de4514516cb5ea3c94de3da3c94de4ff4de33259a59a21d4ff4ff4de59a4de⟩,
⟨105,5,[w 25,w 11,w 8,w 13,w 914,w 20],hints 0x4f44de4de4ce3b04ce3cf3b03b13b13b03d344f4ce4d344f44f4de55544f4523b03ba3ba3d84dd4d93d83c53c54de3d83b03db3b04473d844f5553d84f34ce4d14d13304de4ff4de3fd3b03b43b447b44f4514514183d83da3da⟩
]
def nb17 : Array Node := #[
⟨105,6,[w 137,w 25,w 11,w 8,w 147,w 13,w 20],hints 0x3b04ce3cf5914ce5973b044f4ce4d344f4523b03ba3ba44f5cb5cb44f3d84dd4d93d83b03db3b04473d85bb5bb3d83d844f5553d84f34ce4d14d13fd3b03b43b44ff59a59a4ff47b44f4514514183d83da3da4f44de4de4ce3b13b13b03d34de3322204de4de44f55544f3c53c54de59a4ff4de⟩,
⟨105,6,[w 47,w 137,w 25,w 11,w 8,w 13,w 20],hints 0x58d5913b044f52852844f4523b03ba3ba3d84d94d93d83b03db3b04473d844f5553d85914ff4ff21e3fd3b03b43b447b44f4514514183d83da3da21b4de4de5913b13b13b03d34de44f55544f3c53c54de59a4ff4de4ce4ce5973b052844f52844f4d93d84d93d84ff59a4ff59a4de3384de332⟩,
⟨105,7,[w 137,w 25,w 11,w 8,w 13,w 20],hints 0x2223b05913b032d5974ce4ce32d5975913cf2213b04ce3b067e44f51f44f67e5284ce4ce67e52851f4d367e44f4ce44f67e52843f45267e44f3b03b067e44f43f3ba67e5283b03ba3323d84ce3d832d4d951f4dd32d4d94ce4d93323d851f3d83324d93b03b03323d843f3db3323d83b03b03324d943f44767e3d85553d867e67e44f44f67e67e55555567e3d844f3d83303324f34f332d4ff4ce4ce32d4ff4f34d133221f4ce4d13304ff3fd3fd33259a3b03b033059a3fd3b43324ff3b03b467e4ff47b47b67e67e44f44f67e67e47b45167e4ff44f45133059a4184183324ff3d83d83304ff4183da33259a3d83da33221c4f34f432d4de4ce4de32d4de4f34de3323324ce4ce3324de3b03b13323323d33b13322193b03b03324de3d33d367e4de5554de67e67e44f44f67e67e55555567e4de44f44f3895d13893c567e4de3d83c53324de4ff4de33033059a59a3303304ff4ff3324de59a4de⟩,
⟨105,5,[w 810,w 45,w 11,w 8,w 13,w 20],hints 0x3b54d15973b54514d14d44514433b53bf3bf3c94d94d93c93b53c93c944b3c945152c3c94f34d14ff3b55973b54ff45152b4514fe3c94ff3c94d14de4de5213b53b43b54de4515274514de3c94de3c94fe59a4de⟩,
⟨105,5,[w 47,w 45,w 11,w 8,w 13,w 169],hints 0x3b43b55274514514de4433b53bf3bf4de3c93c94fe3b53c93c944b3c945152c3c94ff4de59a4de4ff3b559a3b54ff45152a4514fd3c94dc3c94de4d14de5215973b54d14514d44514d93c94d93c94d14f34ff4d1⟩,
⟨105,6,[w 45,w 11,w 8,w 13,w 169,w 20],hints 0x32d4d14d14de5204de4de4d14de32d5205213b52253b55974d14d159732d5973b54d13b55ea6d13b43b54de3b54515204515274d14d15275204d44514d14515276cf5274514de4514517224515274de4de5274434434513b53b54514433bf5273b53bf3c94d13c94d95204d94d94d14d93c95203c94fd4de4de3c93323c93c94de3c94fd3324fe4d93b53b53c94433c93c93b53c94d944344b3c95553c972245145172255552c3c94513c97243304f34ff4d14d14ff2244ff59a4de4de59a33e59a4ff4de4de4ff5974ff59a3b53b559a59759a4ff3b53b54ff5404ff72245145172254052a4ff45145159a4fd4fd4ff3c93c94ff4fd4dc59a3c93c9⟩,
⟨105,6,[w 25,w 11,w 8,w 147,w 13,w 169,w 20],hints 0x4ce4de4de4f43b14ce32d3b03b15914ce66f4de5973b144f4ce4d344f52744f44f4de43f3b13bb3bb44f5cb5cb44f3c54d94d93c54de3c53c54fe3b13c53c54473c55b75b73c53c544f52c3c54f34ce4d14d14ff4de59a4de3fe3b13b53b54ff59a59a4ff47b44f4514514093c53c93c9⟩,
⟨105,5,[w 47,w 25,w 11,w 8,w 13,w 367],hints 0x3b14de5913b144f4de52844f4523b13bb3bb3c54d94de3c53cb3cb3c54473c544f52c3c54ff4de59a4de3fe3b13b53b547b44f4514514093c53c93c94de4ce4de4f43e03b14f444f4f844f4d93c54d93c54ff4f44ff521⟩,
⟨105,6,[w 47,w 25,w 11,w 8,w 13,w 169,w 20],hints 0x5914de4de22858d5913b13b03b144f52752744f52744f44f4de43f3b13bb3bb3c54d94d93c54de3c53c54fe3b13c53c54473c544f52c3c55914ff4ff2254ff4de59a4de3fe3b13b53b547b44f4514514093c53c93c94ce4ce4de7a24de7035973b152744f52744f4d93c54d93c54ff59a4ff59a⟩,
⟨105,6,[w 25,w 11,w 8,w 13,w 367,w 20],hints 0x7a23374ce4de4f44de3b12283b15974f44f459732d3e03b14f43b13b17033b15974de4de5977575973b14de3b144f51f44f5274f44f452751f4f844f4f444f44f6fd44f5314de4de5316fd52844f4de44f52743f45244f3b13b144f43f3bb5273b13bb3c54f43c54d951f4d94d94f44d93c551f3c53c54de3c54d93324d94d94de4de3c53323c54d93b13cb3c543f3cb3c53b13c54d943f4473c55553c56fd44f44f6fd55552c3c544f3c532d4f44f44ff51f4ff4ff4f44ff32d51f5214ff3304ff59a4de4de59a33059a4ff4de4de4ff3fe3fe59a3b13b159a3fe3b54ff3b13b54ff47b47b6fd44f44f6fd47b4514ff44f45159a4094094ff3c53c54ff4093c959a3c53c9⟩,
⟨105,7,[w 25,w 11,w 8,w 13,w 169,w 20],hints 0x33733e4ce4ce32d4de4f34de32d4de4ce4de33e22a4f34f42293b15913b132d5974ce4ce32d5975915972273b14ce3b13893896523b06203b14de3b162044f51e44f6205274ce4ce62052751e4d362044f4ce44f62052762052762044f4de44f62044f62044f6205274de4de62052743f43f62044f3b13b162044f43f3bb6205273b13bb3533c54ce3c532d4d951e4d932d4d94ce4d93323c551e3c533e4fd4de4de3323c53323c53373c54de3c53324fd3324fe3534d93b13b13323c543f3c53533c53b13c53324d943f4476203c55553c562062044f44f62062055552c6203c544f3c533033e4f34f332d4ff4ce4ce32d4ff4f34d133e2264ce4d13304ff3304ff33759a4de4de33059a33059a33e4ff4de4de3304ff3fe3fe33759a3b13b133059a3fe3b533e4ff3b13b56204ff47b47b62062044f44f62062047b4516204ff44f45133059a4094093324ff3c53c53304ff4093c933259a3c53c9⟩,
⟨105,7,[w 242,w 25,w 11,w 8,w 13,w 20],hints 0x32d3b159f3b132d5964ce4ce32d59659f59632d3b14ce3b169d44f53044f69d5274ce4ce69d5275304d369d44f4ce44f69d52743f45269d44f3b13b169d44f43f3bb69d5273b13bb32d3c54ce3c532d4d95304dd32d4d94ce4d932d3c55303c53584d93b13cb3323c543f3cb3583c53b13c53324d943f44769d3c55553c569d69d44f44f69d69d55552c69d3c544f3c532d32d50650632d4ff4ce4ce32d4ff5064d132d32d4ce4d13304ff3fe3fe3375993b13b13305993fe3b534b4ff3b13b569d4ff47b47b69d69d44f44f69d69d47b45169d4ff44f4513305994094093324ff3c53c53304ff4093c93325993c53c93895e83894f469d4de4ce4de32d4de5964de32d33e3b13b132d32d59659632d4de3b13b169d4de5274de69d69d44f44f69d69d52752769d4de44f44f32d32d4fd4fe32d4de3c53c532d4de4fd4de32d3323c53c532d4de4ff4de32d3305a559a32d32d4ff4ff32d4de5a54de⟩,
⟨105,6,[w 304,w 30,w 25,w 11,w 8,w 13,w 20],hints 0x3b058c5903b044e52752744e4523b03ba3ba3c44d94d93c43cb3cb3c44463c444e52c3c45904ff4ff3383fd3b03b43b447a44e4504504083c43c83c859f4de4de5913d33b03b13b145444e44f44f3d83c43c53c54de4ff2084de4ce4ce5b23b05963b052744e52744e4d93c44d93c44ff6a34ff5994de3374de389⟩,
⟨105,7,[w 30,w 49,w 25,w 11,w 8,w 13,w 20],hints 0x3b05903b05b24ce4ce5b25903cf3b04ce3b044e51e44e5274ce4ce52751e4d344e4ce44e52743e45244e3b03b044e43e3ba5273b03ba3c44ce3c44d951e4d94d94ce4d93c451e3c44d93b03cb3c443e3cb3c43b03c44d943e4463c45553c45de44e44e5de55552c3c444e3c43304f34f34ff4ce4ce4ff4f34d13384ce4d14ff3304ff3373b03b03303303b44ff47a47a5de44e44e5de47a47a4ff44e44e3304084084ff3c43c44ff4084083323c43c422d59059032d4ce4ce32d5905903384ce4ce6913303fd3873b03b038747a47a5de44e44e5de47a47a38744e44e3324084083323c43c43324084083323c43c46593375993874ff4ff34b4ce4ce4de4f34de4de4ce4de5d94f34f44de3d33d35d93b03b033e3d33b14de3b03b14de4544545de44e44e5de45444f4de44e44f3323d83d84de3c43c44de3d83c55d93c43c54de5d94de5d94ff4ff3305d92094de4ff4de4de5d94de5d93893893385d933e4de3894de⟩,
⟨105,5,[w 164,w 261,w 11,w 8,w 13,w 20],hints 0x58d4d15974d14504d14d44505274504505273c84dc4dc3c84dc3c83c84dc3c845052c3c84d14de4de5214de5925974de4554504514513da3c83c93c97474d159a4d13b43b44505274505273c84dc3c84dc5ea4de59a4de⟩,
⟨105,5,[w 47,w 45,w 261,w 11,w 8,w 13],hints 0x4523b43be3be3cb3cb3c844a3c845052c3c83d53b43b53b54554504514513da3c83c93c958d3b459a3b45414505324504fe3c84dc3c84ff4de40d3b44d14504d44504d93c84d93c84de4d14de5214d14f47474d1⟩,
⟨105,6,[w 45,w 261,w 11,w 8,w 13,w 20],hints 0x3b42303b45974d14d159732d40d3b44d13b44505204505274d14d15275204d44504d14505274424524503b43b44504423be5273b43be3c84d13c84d95204d94d94d14d93c85203c84d93b43cb3c84423cb3c83b43c84d944244a3c85553c874545045074555552c3c84503c832d4d14d14de5204de4de4d14de5ea5205214de3d53d53383b43b433e3d53b54de3b43b54de4554557454504507454554514de4504513323da3da4de3c83c84de3da3c93323c83c932d3304f459a4d14d122f59759759a3b43b459a59759a3383b43b459a54154174545045074554153259a45045059a4fe4fe3383c83c83584fe4dc59a3c83c85ea78f4ff59a4de4de⟩,
⟨105,6,[w 30,w 45,w 11,w 486,w 8,w 13,w 20],hints 0x3b44d140d3b44504d14d44504523b43be3be4d15204d15203b44423b44425404505404504d14fd4d15203b44423b44424fd4505554503c83c84f34d14ff3b45963b44ff4505404505994ff4fd4ff4dc4d14de4de5213d53b43b53b545545045145134b4de4de5ea50a4de4de4fe4de4ff3584de⟩,
⟨105,5,[w 47,w 30,w 45,w 11,w 8,w 459],hints 0x4523b43be3be3cb3cb3c844a3c845052c3c84ff3b45404505404504fd3c84fd3c83d53b43b53b54554504514513da3c83c93c94de59959a4de4d13b440d3b44d14504d44504d93c84d93c84d15995964d14de4d14de521⟩,
⟨105,6,[w 30,w 45,w 11,w 8,w 13,w 459,w 20],hints 0x3304d173d4d12334d15964d13b43b44504d14d44505274504505275274504505273c84d94d93c84d93c83c84d94d93c83c84d93c845052c3c85904d14ff4ff5965996025404505404504fd3c84fd3c84d14de4de5214de5ea33e4de4de5965974de4554504514513da3c83c93c94de59959a4de⟩,
⟨105,5,[w 47,w 164,w 30,w 45,w 11,w 8],hints 0x3c845052c3c84ff45052a4504fd3c84dc3c84554504514513da3c83c93c94de4ff58d4de3b44523be3be3cb3cb3c844a5993b43b43d53b53b54d14504d44504d93c84d93c84d14f34ff4d14de4d14de52140d3b4⟩,
⟨105,6,[w 164,w 30,w 45,w 11,w 8,w 13,w 20],hints 0x2354d15964d14504d14d44505274504505273c84d94d93c84d93c83c84d93c845052c3c84f34d15925964ff4ff45052a4504fd3c84dc3c84d14de4de5214de5965974de4554504514513da3c83c93c94de4ff22f4de6024d173d4d13b43b44505274505273c84d93c84d95994ff5ea4de34b4de⟩,
⟨105,5,[w 612,w 30,w 11,w 8,w 13,w 20],hints 0x3b44d140d3b44504d14d44504923b43be3be3c85024d13c83b43c83c844a3c84505553c84d14de4de5213d53b43b53b54554504514513da3c83c93c94d14ff4d14f33b44423b44ff45052a4504ff3c84dc3c84fd4de59a4de4ff⟩,
⟨105,6,[w 30,w 45,w 11,w 8,w 13,w 203,w 20],hints 0x4d15204d15203b44d140d3b44423b44504d14d44505274504505274923b43be3be3c85204d13c84d93c83b43c844a3c84505553c84f34d12374ff4ff6024ff3b45993b44ff45052a4505993c84ff3c84d14de4de52134b4de4de5ea3d53b43b53b54554504514513da3c83c93c94de4ff59a4de⟩,
⟨105,6,[w 198,w 30,w 45,w 11,w 8,w 13,w 20],hints 0x3b44d140d3b44504d14d44504923b43be3be4d14d94d95253cb3b44d94d945052c4504f34d14ff3b45993b44ff45052a4504fd4d94dc4dc4d14de4de5213d53b43b53b54554504514514d94de4de4fe4de4ff59a4de3384d132d4d14423b44505274505273c83c85994ff5994ff5ea4de34b4de⟩,
⟨105,5,[w 278,w 47,w 45,w 11,w 8,w 13],hints 0x4523b53bf3bf3cb3cb3c944b3c945152c3c94ff3b559a3b54ff45152a4514fd3c94dc3c95973b54d14514d44514dd3c94d93c94d15064ff4d132d3b54de4515274514fe3c94de3c94de59a4ff4de5214de⟩,
⟨105,6,[w 47,w 30,w 45,w 11,w 8,w 13],hints 0x5274424524503b43b44504423be5273b43be4d93b43cb3c84423cb3c83b43c84d944244a3c85553c86d64504506d655552c3c84503c84ff2354ff5993b43b45992335994ff3b43b44ff5404ff6d64504506d654052a4ff4504505994fd4fd4ff3c83c84ff4fd4dc5993c83c84de3d53d56c93b43b42253d53b54de3b43b54de4554556d64504506d64554514de45045121e3da3da4de3c83c84de3da3c96c93c83c94de5a54de6c94ff4ff2305a559a4de4ff4de73d32d40d4d13b43b44d15274d15204504505205274d44d14504505204d94d94d13c83c84d14d94d95203c83c84d14ff4d13305994f36024ff4ff4d15994d15204de4de4d123a4d14d14de4de5206c9521⟩,
⟨105,7,[w 30,w 45,w 11,w 8,w 13,w 20],hints 0x32d3b423b3b432d5964d14d132d59632d40d32d3b44d13b45ee4505204505ee5274d14d15ee5275204d45ee4504d14505ee5274424525ee4503b43b45ee4504423be5ee5273b43be32d3c84d13c832d4d95204d932d4d94d14d932d3c85203c82394d93b43cb3323c84423cb2383c83b43c83324d944244a5ee3c85553c85ee5ee4504505ee5ee55552c5ee3c84503c832d6a33304f35ee4ff4d14d12364ff5964ff6025993b43b42345995965993384ff3b43b45ee4ff5404ff5ee5ee4504505ee5ee54052a5ee4ff4504503325994fd4fd3384ff3c83c82324ff4fd4dc3325993c83c85ea32d4d14d15ea4de5204de5ea4de4d14de5ea5ea5205215ea4de3d53d55ea5ea3b43b45ea2263d53b55ea4de3b43b55ee4de4554555ee5ee4504505ee5ee4554515ee4de4504515ea21f3da3da5ea4de3c83c85ea4de3da3c95ea5ea3c83c95ea4de5a54de5ea5ea4ff4ff5ea2315a559a5ea4de4ff4de⟩,
⟨105,6,[w 164,w 30,w 25,w 11,w 8,w 13,w 20],hints 0x58c4ce5964ce44e4ce4d344e52744e44e5273c44d94d93c44d93c43c44d93c444e52c3c44f34ce4d14d14ff5925964ff47a44e4504504083c43c83c84ce4de4de4f44de5965974de45444e44f44f3d83c43c53c54de4ff20a4de7a94ce5904ce3b03b044e52744e5273c44d93c44d97934ff5994ff3894de3374de⟩,
⟨105,6,[w 47,w 30,w 45,w 25,w 11,w 8,w 13],hints 0x4523b03ba3ba3cb3cb3c44463c444e52c3c43fd3b03b43b447a44e4504504083c43c83c858c3b05903b054044e54044e4fd3c44fd3c44ff4ff3d33b03b13b145444e44f44f3d83c43c53c54de6c920b4de4de5905914de3cf3b04ce44e4d344e4d93c44d93c44ce3304d14d14ce4f37a94ce4de4ce4de51f⟩,
⟨105,7,[w 30,w 45,w 25,w 11,w 8,w 13,w 20],hints 0x3b023e3b05964ce4ce59632d3cf3b04ce3b044e51e44e5274ce4ce52751e4d344e4ce44e52743e45244e3b03b044e43e3ba5273b03ba3c44ce3c44d951e4d94d94ce4d93c451e3c44d93b03cb3c443e3cb3c43b03c44d943e4463c45553c45ee44e44e5ee55552c3c444e3c432d33033032d4ce4ce32d32d4d16023fd3fd6023b03b03303fd3b43383b03b45ee47a47a5ee44e44e5ee47a4505ee44e4503304084083323c43c43304083c83323c43c86a33304f33874ce4ce23d5965963903b03b03905965963383b03b03875405405ee44e44e5ee54054038744e44e3324fd4fd3323c43c43324fd4fd3323c43c466632d4ff3875ee4ff32d4ce4ce4de51e4de4de4ce4de5ea51e51f4de3d33d35ea3b03b033e3d33b14de3b03b14de4544545ee44e44e5ee45444f4de44e44f3323d83d84de3c43c44de3d83c55ea3c43c54de5ea4de5ea5ea5ea3305ea20c4de5ea4de4de5ea4de5ea3893893385ea34b4de3894de⟩,
⟨105,7,[w 511,w 30,w 11,w 8,w 13,w 20],hints 0x32d3b45903b432d5964f34f332d59659059632d3b44f33b46a345053b4506a35274f34f36a352753b4f76a34504f34506a35274424526a34503b43b46a34504423be6a35273b43be32d3c84f33c832d4d953b4d932d4d94f34d932d3c853b3c83324d93b43cb3323c84423cb3323c83b43c83324d944244a6a33c85553c86a36a34504506a36a355552c6a33c84503c869f32d50650669f4de4f34de69f4de5064de69f69f4f34f469f4de3d53d569f69f3b43b469f33e3d53b569f4de3b43b56a34de4554556a36a34504506a36a34554516a34de45045169f3323da3da69f4de3c83c869f4de3da3c969f69f3c83c932d5ee3304d16a34ff4f34d13304ff5b24ff3305993b43b43305995b25996b74ff3b43b46a34ff5274ff6a36a34504506a36a35275276a34ff4504503305994d94dc3304ff3c83c83304ff4d94d93305993c83c869f4ff4de4de69f5a533059a69f5a54de4de69f4ff69f4ff⟩
]
def nb18 : Array Node := #[
⟨105,6,[w 30,w 675,w 11,w 8,w 13,w 203,w 20],hints 0x4ce5204ce5203b04ce3cf3b04423b044e4ce4d344e52a44e44e52a4903b03ba3ba3c45204ce3c44dc3c43b03c44463c444e5553c44f34ce4d14d17eb4ff3fd3b03b43b447a44e4504504083c43c83c84ce4de4de4f43374de4de6de3d33b03b13b145444e44f44f3d83c43c53c54de4ff59a4de⟩,
⟨105,6,[w 198,w 30,w 25,w 8,w 13,w 203,w 20],hints 0x4ce4d94d95233b04ce3cf3b03cb3cb44e4ce4d344e52744e44e4d94903b03ba3ba4f34ce4d14d14fd4d94dc4dc3fd3b03b43b447a44e4504504ce4de4de4f44d94de4de4fe3d33b03b13b145444e44f44f4de4ff59a4de3c44ce5903c43873c44463c43c452744e3c43c83c84083c43c53c53d83c4⟩,
⟨105,6,[w 30,w 25,w 11,w 8,w 13,w 833,w 20],hints 0x4ce4ce3b051e5b23b03b05965b23b044e52f52744e44e55555544e4523b03ba3ba3c451e5233c43c44d95b63c43cb3cb3c44463c444e5553c453b4ff4ff5203304ff4ff6023fd3b03b43b447a44e4504504083c43c83c85304de4de51f3374de4de3893d33b03b13b145444e44f44f3d83c43c53c54de4ff59a4de⟩,
⟨105,7,[w 30,w 25,w 11,w 8,w 13,w 203,w 20],hints 0x3384ce4ce32d51e51e32d4ce4ce24351e51e3b05903b05b24ce4ce5b25903cf3b04ce3b033266243e3b03873b044e51e44e5274ce4ce52751e4d344e4ce44e52762d52744e38744e44e62d44e52738752752749049044e3b03b044e4903ba5273b03ba3c44ce3c45b651e51e5b64ce4ce3c451e3c424269a4d93c43873c42423b03b03c43323c43323324463c45553c462d44e44e62d5555553c444e3c43324f34f34ff4ce4ce4ff4f34d12384ce4d13323303304ff3904ff4ff3304ff2413903904ff3fd3fd5993b03b05993fd3b44ff3b03b44ff47a47a62d44e44e62d47a4504ff44e4505994084084ff3c43c44ff4083c85993c43c83584ce4ce4de4f34de4de4ce4de6264f34f435862634b4de3894de4de6264de6263893894de3d33d36263b03b03533d33b14de3b03b14de45445462d44e44e62d45444f4de44e44f3323d83d84de3c43c44de3d83c56263c43c54de5a54de6264ff4ff3325a559a4de4ff4de⟩,
⟨105,6,[w 30,w 25,w 11,w 688,w 8,w 13,w 20],hints 0x3b058c5903b044e52752744e4523b03ba3ba4ce4ce5b23b05963b052744e52744e3c44d94d93c43cb3cb3c44463c444e52c3c43c44d94d93c45904ff4ff3383fd3b03b43b447a44e4504505994ff4ff5994083c43c83c859f4de4de5913d33b03b13b145444e44f44f3374de4de3893d83c43c53c54de4ff59a4de⟩,
⟨105,6,[w 198,w 264,w 30,w 25,w 8,w 13,w 20],hints 0x3cb4ce3cf3cb44e4ce4d344e4953cb3ba3cb5024ce4d14d140b3cb3b43cb47a44e4504504dd4de4de4f43db3cb3b13cb45444e44f44f4de4ff59a4de5234d94d93cb5b03cb4d944e52744e4dc4dc4fd4d94fe4de4d94de3c44ce5ae3c44463cb3c452744e3c43c83c84083c43c53c53d83c43c44d97f03c4⟩,
⟨105,7,[w 198,w 30,w 25,w 11,w 8,w 13,w 20],hints 0x3b05903b05b24ce4ce5b25903cf3b04ce3b044e51e44e5274ce4ce52751e4d344e4ce44e52749049044e3b03b044e4903ba5273b03ba2464ce4ce4d951e4d94d94ce4d933251e5233323323cb2423b03b04d93324d94d95554d969a44e44e69a55552c4d944e44e3324f34f34ff4ce4ce4ff4f34d12394ce4d14ff3fd3fd5993b03b05993fd3b44ff3b03b44ff47a47a69a44e44e69a47a4504ff44e4505994fd4fd4ff4d94d94ff4fd4dc5994d94dc3584ce4ce4de4f34de4de4ce4de6934f34f44de3d33d36933b03b03533d33b14de3b03b14de45445469a44e44e69a45444f4de44e44f3324d94d94de4fd4de4de4d94de6934fd4fe4de5a54de6934ff4ff3325a559a4de4ff4de24559059032d4ce4ce32d5905903384ce4ce5e533243e3873b03b038744e44e69a52752769a44e44e38752752762d2423c43874d93c43325995993904ff4ff3905995993324ff4ff3896933896934de4de69335334b3894de4de⟩,
⟨105,6,[w 30,w 25,w 11,w 8,w 13,w 651,w 20],hints 0x51e4ce5904ce5904ce5964ce3b03b044e4ce4d344e55544e44e55552744e44e5273c44cb4ce3c47f03c43c44d95b03c43c45963c444e5553c44f34ce4d14d14ff5995994ff4ff5995994ff47a44e4504504083c43c83c84ce4de4de4f44de3893374de4de5965974de45444e44f44f3d83c43c53c54de4ff59a4de⟩,
⟨105,6,[w 30,w 25,w 656,w 11,w 8,w 13,w 20],hints 0x58c4ce5964ce44e4ce4d344e52744e44e5273c44d94d93c44d93c43c44d93c444e52c3c479e4ce5904ce3b03b044e52744e5273c44d93c44d94f34ce4d14d14ff5995994ff47a44e4504504083c43c83c84ff3383904ff4ce4de4de4f44de5965974de45444e44f44f3d83c43c53c54de3893374de4de4ff59a4de⟩,
⟨105,6,[w 47,w 264,w 30,w 25,w 11,w 8,w 13],hints 0x4523b03ba3ba3cb3cb3c44463c444e5553c43fd3b03b43b447a44e4504504083c43c83c83d33b03b13b145444e44f44f3d83c43c53c54de4ff59a4de58c3b05903b052744e52744e4d93c45994ff5994ff5904de5914de3cf3b04ce44e4d344e4cb3c44ce3c44ce4f34d14d14de4ce4de4f44ce51e79e4ce⟩,
⟨105,7,[w 264,w 30,w 25,w 11,w 8,w 13,w 20],hints 0x3b024a3b05964ce4ce59632d3cf3b04ce3b044e55044e5274ce4ce5275504d344e4ce44e52743e45244e3b03b044e43e3ba5273b03ba32d32d4cb32d4ce4ce3c43323c42463b03cb3c443e3cb3c43b03c433243e4463c45553c46a944e44e6a95555553c444e3c432d4f34f34ff4ce4ce4ff4f34d132d4ce4d14ff3fd3fd5993b03b05993fd3b44ff3b03b44ff47a47a6a944e44e6a947a4504ff44e4505994084084ff3c43c44ff4083c85993c43c832d4ce4ce4de4f34de4de4ce4de6a54f34f44de3d33d36a53b03b03533d33b14de3b03b14de4544546a944e44e6a945444f4de44e44f3323d83d84de3c43c44de3d83c56a53c43c54de5a54de6a54ff4ff3325a559a4de4ff4de5f333251e3874ce4ce2495965963383b03b02485965963383b03b03875275276a944e44e6a952752738744e44e63632d4d93873c43c43325995993304ff4ff3305995993324ff4ff3896a53896a54de4de6a533834b3894de4de⟩,
⟨105,6,[w 25,w 11,w 8,w 147,w 13,w 595,w 20],hints 0x4ce4de4de4f43b04ce3cf3b03d33b13b15914ce7914de5973b044e4ce4d344e44e45444f44f4523b03ba3ba44e5cb5cb44e3c44d94d93c43c43d83c53c53cb3cb3c44463c45b75b73c43c444e52c3c44f34ce4d14d14ff4de59a4de3fd3b03b43b44ff59a59a4ff47a44e4504504083c43c83c8⟩,
⟨105,6,[w 30,w 25,w 11,w 8,w 13,w 662,w 20],hints 0x4ce51e4ce51e3b04ce3cf3b043e3b03b043e44e4ce4d344e44e55555544e4523b03ba3ba4ce51e4ce51e3c43c43b043e3b043e55544e55544e4f34ce4d14d165c4ff4ff3383fd3b03b43b447a44e4504505994ff4ff5994ce4de4de4f43374de4de3893d33b03b13b145444e44f44f5bb4de4de5b74de4ff59a4de⟩,
⟨105,6,[w 47,w 30,w 25,w 11,w 8,w 147,w 13],hints 0x58c3b04523b03ba3ba44e59045344e3cb3cb3c44463c45903d23c43c444e52c3c43fd3b03b43b44ff5995994ff47a44e4504504083c43c83c83d33b03b13b14de5905914de45444e44f44f3d83c43c53c54de4ff59a4de3cf3b03874ce4ce44e4d344e4d93c44d93c44ce4f34d14d14de4ce4de4f4⟩,
⟨105,7,[w 30,w 25,w 11,w 8,w 147,w 13,w 20],hints 0x3b024e3b032d4ce4ce32d32d3cf6b024e5903874ce4ce66d32d5963873b03b044e51e44e5274ce4ce52751e4d344e4ce44e52743e45244e3b03b044e43e3ba5273b03ba44e5fa44e5ca3875ca5ca5fa5ca44e38744e3c44ce3c44d951e4d94d94ce4d93c451e3c44d93b03cb3c443e3cb3c43b03c44d943e4463c43383c45b63325b65b624d5b63c43323c43c45553c45fa44e44e5fa55552c3c444e3c432d4f34f34ff4ce4ce4ff4f34d132d4ce4d14ff3fd3fd5993b03b05993fd3b44ff3b03b44ff3904ff5993385995993905994ff3384ff4ff47a47a5fa44e44e5fa47a4504ff44e4505994084084ff3c43c44ff4083c85993c43c832d4ce4ce4de4f34de4de4ce4de5fc4f34f44de3d33d35fc3b03b02273d33b14de3b03b14de5fc4de5fc38938924c5fc34b4de3894de4de4544545fa44e44e5fa45444f4de44e44f2213d83d84de3c43c44de3d83c55fc3c43c54de5a54de5fc4ff4ff2125a559a4de4ff4de⟩,
⟨105,6,[w 278,w 47,w 25,w 11,w 8,w 13,w 20],hints 0x58d5913b144f52752744f4523b13bb3bb3c54d94d93c53cb3cb3c54473c544f52c3c55914ff4ff23a3fe3b13b53b547b44f4514514093c53c93c94ce4ce5973b152744f52744f4d93c54d93c54ff59a4ff59a2284de32d3b14de44f52744f4fe3c54de3c54de59a4ff4de7034de⟩,
⟨105,6,[w 30,w 25,w 11,w 668,w 8,w 13,w 20],hints 0x3b04ce3cf3b044e4ce4d344e4523b03ba3ba4ce51e4ce5903b043e3b043e52744e52744e4ce4d94d95233b043e3b043e4d944e52c44e3c43c44f34ce4d14d13fd3b03b43b447a44e4504505994ff4ff5994fd4d94dc4dc4ce4de4de4f43d33b03b13b145444e44f44f3374de4de3894d94de4de4fe4de4ff59a4de⟩,
⟨105,7,[w 47,w 30,w 25,w 11,w 8,w 13,w 20],hints 0x32d32d58c32d5905903b024e3b044e6b044e5275905275276b052744e59044e52743e45244e3b03b044e43e3ba5273b03ba3c424a3c44d95904d94d932d4d93c45903c44d93b03cb3c443e3cb3c43b03c44d943e4463c45553c46b044e44e6b055552c3c444e3c432d5905904ff32d4ff4ff5904ff32d23e23b4ff3fd3fd5993b03b05993fd3b44ff3b03b44ff47a47a6b044e44e6b047a4504ff44e4505994084084ff3c43c44ff4083c85993c43c832d59f59f4de5904de4de59f4de6b25905914de3d33d36b23b03b02293d33b14de3b03b14de4544546b044e44e6b045444f4de44e44f2223d83d84de3c43c44de3d83c56b23c43c54de5a54de6b24ff4ff2135a559a4de4ff4de5fa24e4ce3875904ce63c32d5963873b03b03875275276b044e44e6b052752738744e44e3324d94d93383c43c42514d94d93323c43c43904ff4ff3305995993304ff4ff3905995993894de4de6b225033e6b24de4de3896b2389⟩,
⟨105,8,[w 30,w 25,w 11,w 8,w 13,w 20],hints 0x2523b05903b032d5964ce4ce32d5965903cf24f3b04ce3b038744e51e44e3875274ce4ce38752751e4d338744e4ce44e38752743e45238744e3b03b038744e43e3ba3875273b03ba24b3c44ce3c432d4d951e4d932d4d94ce4d93323c451e3c42474d93b03cb3323c443e3cb2443c43b03c43324d943e4463873c45553c438738744e44e38738755552c3873c444e3c43302404f34f332d4ff4ce4ce32d4ff4f34d123f23c4ce4d13904ff3fd3fd3905993b03b03305993fd3b422e4ff3b03b43874ff47a47a38738744e44e38738747a4503874ff44e4503305994084083324ff3c43c43304ff4083c83325993c43c838922c4ce4ce3894de4f34de3894de4ce4de3893894f34f43894de3d33d33893893b03b038922b3d33b13894de3b03b13874de45445438738744e44e38738745444f3874de44e44f3892233d83d83894de3c43c43894de3d83c53893893c43c53894de5a54de3893894ff4ff3302145a559a32d4de4ff4de⟩,
⟨106,5,[w 418,w 117,w 12,w 9,w 10,w 21],hints 0x3b256d56f3b242c52752742c4363b23bc3bc3c24ee4ee3c23cb3cb3c24263c242c52d3c256f4f14f133c3d63b23b73b743d42c4314313d93c23c73c74e94e95b33b257b3b252742c52742c4ee3c24ee3c24f157b4f157a⟩,
⟨106,6,[w 82,w 117,w 12,w 9,w 10,w 21],hints 0x3b256f3b25b34e94e95b356f3d03b24e93b242c51e42c5274e94e952751e4eb42c4e942c52741e43642c3b23b242c41e3bc5273b23bc3c24e93c24ee51e4ee4ee4e94ee3c251e3c24ee3b23cb3c241e3cb3c23b23c24ee41e4263c25603c271942c42c71956052d3c242c3c232c4e94e94f151e4f14f14e94f133c51e5214f13d63d633c3b23b232c3d63b74f13b23b74f143c43c6c542c42c71943c42d4f142c42d32c3d73d74f13c23c24f13d73c332c3c23c325456f56f57b4e94e957b56f57b33c4e94e971d32c40057b3b23b257b46046071942c42c6c546043d57b42c42c57b40740732c3c23c232c4073d957b3c23c232c33c57a57b4f14f1⟩,
⟨106,5,[w 165,w 117,w 12,w 9,w 10,w 21],hints 0x56d4e95774e942c4e94eb42c52742c42c5273c24ee4ee3c24ee3c23c24ee3c242c52d3c24e94f14f15214f15745774f143d42c4314313d93c23c73c781d4e957b4e93b23b242c52742c5273c24ee3c24ee3314f157b4f1⟩,
⟨106,5,[w 50,w 46,w 117,w 12,w 9,w 10],hints 0x4363b23bc3bc3cb3cb3c24263c242c52d3c23d63b23b73b743d42c4314313d93c23c73c756d3b257b3b254142c53242c5153c24ee3c25164f13d03b24e942c4eb42c4ec3c24ec3c24f14e94f15214e951181d4e9⟩,
⟨106,6,[w 46,w 117,w 12,w 9,w 10,w 21],hints 0x3b22573b25774e94e95773313d03b24e93b242c51e42c5274e94e952751e4eb42c4e942c52741e43642c3b23b242c41e3bc5273b23bc3c24e93c24ec51e4ec4ec4e94ec3c251e3c24ec3b23cb3c241e3cb3c23b23c24ec41e4263c25603c271b42c42c71b56052d3c242c3c232c4e94e94f151e4f14f14e94f133151e5214f13d63d633c3b23b232c3d63b74f13b23b74f143d43d6cc42c42c71b43d4314f142c43132c3d93d94f13c23c24f13d93c732c3c23c771f32c51157b4e94e925657757757b3b23b257b57757b33c3b23b257b54154171b42c42c6cc54153257b42c42c57b51551532c3c23c232c5154ee57b3c23c232c33151657b4f14f1⟩,
⟨106,5,[w 26,w 12,w 9,w 10,w 823,w 21],hints 0x51f4f13b34e65b33b33b34f15b33b342d4e64ea42d42d4f152742d4363b33bd3bd3c34f04ec3c33c35b54f13c33cb3cb3c34273c342d52d3c35114e64e94e932c4f15164f14003b33b73b746042d4314314073c33c73c7⟩,
⟨106,6,[w 510,w 26,w 12,w 9,w 10,w 21],hints 0x3b256f3b25b34e64e65b356f3e13b24e63b242d51e42d5274e64e652751e4ea42d4e642d52741e43642d3b23b242d41e3bc5273b23bc3c34e63c34ec51e4ec4ec4e64ec3c351e3c34ec3b23cb3c341e3cb3c33b23c34ec41e4263c35603c37f642d42d7f656052d3c342d3c332c51151157b4e64e657b5114e933c4e64e932c32c3fb57b3b23b257b32c57b33c3b23b257b4604607f642d42d7f646043157b42d43157b40740732c3c33c332c4073c757b3c33c72594e64e64f151e4f14f14e64f133c51e51f75c32c3b34f13b23b34f15314f17f642d42d7f65315284f142d42d32c4ec4ec4f13c33c34f14ec4f132c3c33c34f133c4f17f857b51674f32c74f4f157b4f1⟩,
⟨106,5,[w 26,w 12,w 9,w 10,w 509,w 21],hints 0x4e64f14f151f56f51f57751f3b33b342d52e52742d52742d42d4f152742d42d5273c34ec4ec3c34f13c33c332c4ec3c33c34ec3c342d52d3c356f51f5215215164f157b4f157757b57b33c46042d4314314073c33c73c7⟩,
⟨106,5,[w 50,w 26,w 474,w 12,w 9,w 10],hints 0x4363b33bd3bd3cb3cb3c34273c342d52d3c34f13b356f3b34f142d52842d4ec3c34f13c34003b33b73b746042d4314314073c33c73c75164f157b4f13e13b352e42d52742d4ec3c34ec3c34f14e64f151f51f57b521521⟩,
⟨106,6,[w 26,w 474,w 12,w 9,w 10,w 21],hints 0x3b325c3b357751f51f5773313e13b351f3b342d51f42d52733152e52751f52742d33142d52741f43642d3b33b342d41f3bd5273b33bd3c355d3c34ec51f4ec4ec55d4ec3c351f3c34ec3b33cb3c341f3cb3c33b33c34ec41f4273c35603c36f942d42d6f956052d3c342d3c379f32c4e64f151f4f14f15774f133c3b33b325b5775774f13b33b34f15314f16f942d42d6f95315284f142d42d32c4ec4ec4f13c33c34f14ec4f132c3c33c332c32c32c57b51f51f57b32c52133151f52132c40040057b3b33b357b4003b733c3b33b757b4604606f942d42d6f946043157b42d43157b40740732c3c33c332c4073c757b3c33c732c6ff51657b4f14f157b74957b3314f14f1⟩,
⟨106,6,[w 26,w 117,w 12,w 9,w 144,w 10,w 21],hints 0x3b24e63d056f4e65773b242c4e64ea42c4363b23bc3bc42c5c85c842c3c24ec4ec3c23cb3cb3c24263c25b45b43c23c242c52d3c24e64f14f151f3d43b23b33b34f133c32c4f143c42c42d42d3d73c23c33c35114e64e94e94003b23d63b232c57b57b33c46042c43d42c4073c23d93c25164f1⟩,
⟨106,6,[w 50,w 26,w 117,w 12,w 9,w 10,w 21],hints 0x56d56f3b242c52752742c4363b23bc3bc3c24ec4ec3c23cb3cb3c24263c242c52d3c256f4f14f125c3d43b23b33b343c42c42d42d3d73c23c33c356f57b57b2574003b23d63b246042c43d42c4073c23d93c25164f14e64e65773b252742c52742c4ec3c24ec3c24f132c4f133c33b57b32c57b⟩,
⟨106,7,[w 26,w 117,w 12,w 9,w 10,w 21],hints 0x25f3b256f3b23315774e64e633157756f3d025e3b24e63b261242c51e42c6125274e64e661252751e4ea61242c4e642c61252741e43661242c3b23b261242c41e3bc6125273b23bc32c3c24e63c232c4ec51e4ec32c4ec4e64ec32c3c251e3c232c4ec3b23cb32c3c241e3cb32c3c23b23c232c4ec41e4266123c25603c261261242c42c61261256052d6123c242c3c232c32c4e64e632c4f151e4f132c4f14e64f132c25d51e51f32c4f13d43d432c25a3b23b232c32c3d43b332c4f13b23b36124f143c43c61261242c42c61261243c42d6124f142c42d32c32c3d73d732c4f13c23c232c4f13d73c332c32c3c23c332c32c51151132c57b4e64e632c57b5114e932c2584e64e932c32c40040032c57b3b23b232c57b4003d632c2553b23b261257b46046061261242c42c61261246043d61257b42c42c32c57b40740732c32c3c23c232c32c4073d932c57b3c23c232c32c64651661257b4f14f1⟩
]
def nb19 : Array Node := #[
⟨106,5,[w 558,w 12,w 9,w 10,w 225,w 21],hints 0x5104f14f14e93b24e93e13b23b73b742d4e94eb42d52b42d42d4f14913b23bc3bc3c34f04ee3c34f13c33c34ee3b23c33c34263c342d5603c35104e95164e97e44f13ff3b23b63b646042d4314314073c33c73c7⟩,
⟨106,4,[w 515,w 12,w 9,w 10,w 21],hints 0x3b64e941d3b64314e94eb4314933b63c03c03c74f04ee3c73b63c73c742a3c74315603c755f4f14f14e93b73b73b64f143152b4314f13c74f13c74ee⟩,
⟨106,5,[w 46,w 12,w 9,w 10,w 225,w 21],hints 0x55f4f14f14e93b64e941d3b63b73b74314e94eb4315284314314f14933b63c03c03c74f04ec3c74f13c73c74ec3b63c73c742a3c74315603c75104e92624f15164f15163b657b3b651643152b43151b3c74ee3c7⟩,
⟨106,5,[w 26,w 12,w 9,w 10,w 478,w 21],hints 0x5114f13b34e65b33b33b34f15b33b342d4e64ea42d42d4f156042d4363b33bd3bd3c34f04ec3c33c35154f13c33cb3cb3c34273c342d5603c35194e64e94e932c4f15164f14003b33b73b746042d4314314073c33c73c7⟩,
⟨106,6,[w 26,w 12,w 9,w 10,w 225,w 21],hints 0x33c5105114f14e64f14f15104f12644e64e63b256f3b25b34e64e65b356f3e13b24e63b232c7fa3b33b24f13b342d51f42d5284e64e652851f4ea42d4e642d52875e52842d4f142d42d75e42d5284f14f152849149142d3b23b242d4913bc5283b23bc3c34e63c34ec51f4f04ec4e64ec3c351f3c34ec4f14f13c37f33c33c34f13c34ec7964ec4ec3b23b23c332c3c33c33b23c34ec32c4263c35603c375e42d42d75e5605603c342d3c332c5105105164e64e65165104e92634e64e932c32c32c5164f14f151632c5162614f14f15163ff3ff57b3b23b257b3ff3b65163b23b651646046075e42d42d75e46043151642d43157b4074075163c33c35164073c757b3c33c7⟩,
⟨106,5,[w 26,w 12,w 9,w 10,w 946,w 21],hints 0x4e64f14f151156f5115775113b33b342d51151342d56042d42d4f152842d42d5283c34ec4ec3c34f13c33c35154ec3c33c34ec3c342d5603c351151651655f5164f157b4f151657b57b51646042d4314314073c33c73c7⟩,
⟨106,5,[w 50,w 467,w 26,w 12,w 9,w 10],hints 0x4363b33bd3bd3cb3cb3c34273c342d5603c34003b33b73b746042d4314314073c33c73c74f13b356f3b34f142d52842d4ec3c34f13c34f151657b4f13e13b351142d51342d4ec3c34ec3c351651151655f4f14e64f1511⟩,
⟨106,6,[w 467,w 26,w 12,w 9,w 10,w 21],hints 0x3b32673b35775115115773313e13b35113b342d55d42d52851151152855d51342d51142d52841f43642d3b33b342d41f3bd5283b33bd3c35113c34ec32c4ec4ec5114ec3c332c3c34ec3b33cb3c341f3cb3c33b33c34ec41f4273c35603c37a542d42d7a55605603c342d3c332c51151151655d51651651151633155d55f51640040057b3b33b357b4003b75163b33b75164604607a542d42d7a546043151642d43157b4074075163c33c35164073c757b3c33c770532c4e64f15114f14f15774f133c3b33b32665775774f13b33b34f15284f17a542d42d7a55285284f142d42d7944ec4ec4f13c33c34f14ec4f16f63c33c34f157b4f132c51651632c57b57b4f15164f1⟩,
⟨106,5,[w 46,w 749,w 12,w 9,w 10,w 21],hints 0x3b64e940e3b64314e94eb4314363b63c03c03d94f04ec3d93b63db3b642b3d94315603d955f4f14f14e93b73b73b63d64f14315414313c73c74f13d95104e95163b65773b65164315414315153d95163d957b4f1⟩,
⟨106,5,[w 50,w 135,w 46,w 12,w 9,w 10],hints 0x4363b63c03c03b63db3b642b3d94315603d95163b657b3b651643152b43151b3d94ee3d93b73b73b63d64f14315604313c73c74f157b5164f140e3b64e94314eb4314f03d94ec3d94e95105164e94f155f4f14e9⟩,
⟨106,6,[w 135,w 46,w 12,w 9,w 10,w 21],hints 0x3b626a3b65774e94e957733140e3b64e93b64315214315284e94e95285214eb4314e94315284224364313b63b64314223c05283b63c03d94e93d94ec5214f04ec4e94ec3d95213d94ec3b63b63d94223db3d93b63b64ec42242b3d95603d96d24314316d25605603d94313d97c532c5105164e94e951657751657b3b63b657b57757b5163b63b65165415167c34314316d254152b51643143157b51b51b5163d93d951651b4ee57b3d93d933155e55f4f14e94f14f155e4f132c4e94e94f13b63b732c3d63b72633b63b64f13d63d64f15604f16d24314317c35605604f14314316ca5e93c74f13d93c74f15164f132c57b57b2695165164f157b4f1⟩,
⟨106,5,[w 26,w 12,w 9,w 10,w 580,w 21],hints 0x5114f14f14e63b24e63d03b23b33b33b23d442d4e64ea42d42d4f156042d4363b23bc3bc3d74f04ec3d73c33c34f13d73b23db3b24273d742d5603d75104e64e94e932c4f15164f13ff3b23b63b646042d4314314173d73d93d9⟩,
⟨106,6,[w 135,w 26,w 12,w 9,w 144,w 10,w 21],hints 0x3b24e63d056f4e65773b242d4e64ea42d4363b23bc3bc42d5c95c942d3d74f04ec3d73b23db3b24273d75ba5ba3d73d742d5603d75104e64e94e93ff3b23b63b651657b57b51646042d4314314173d73d93d95114f14f14e63b33b33b23d44f132c26c4f14f142d56042d3c33c34f157b5164f1⟩,
⟨106,6,[w 50,w 135,w 26,w 12,w 9,w 10,w 21],hints 0x56d56f3b242d52852842d4363b23bc3bc3d74ec4ec3d73b23db3b24273d742d5603d756f51651626a3ff3b23b63b646042d4314314173d73d93d92674f14f156f3b33b33b23d44f142d56042d3c33c34f157b5164f14e64e65773b252842d52842d4ec3d74ec3d751657b51657b4f133c4f132c⟩,
⟨106,7,[w 135,w 26,w 12,w 9,w 10,w 21],hints 0x26e3b256f3b23315774e64e633157756f3d026d3b24e63b267d42d51f42d67d5284e64e667d52851f4ea67d42d4e642d67d52841f43667d42d3b23b267d42d41f3bc67d5283b23bc32c3d74e63d732c4ec51f4f032c4ec4e64ec32c3d751f3d732c4ec3b23b232c3d741f3db32c3d73b23b232c4ec41f42767d3d75603d767d67d42d42d67d67d56056067d3d742d3d732c32c51051032c5164e64e632c5165104e932c26b4e64e932c5163ff3ff32c57b3b23b232c57b3ff3b632c5163b23b667d51646046067d67d42d42d67d67d46043167d51642d43132c57b41741732c5163d73d732c5164173d932c57b3d73d932c26851051132c4f14e64f132c4f15104f132c32c4e64e632c4f13b23b332c32c3d43b332c2653b23b232c4f13d43d467d4f15604f167d67d42d42d67d67d56056067d4f142d42d3885d03883c367d4f13d73c332c4f15164f132c32c57b57b32c32c51651632c4f157b4f1⟩,
⟨106,5,[w 750,w 46,w 12,w 9,w 10,w 21],hints 0x3b74e95773b74314e94eb4314223b73c13c13c74ec4ec3c73b73c73c742b3c743152d3c75104e95163b75773b751643152b4315153c75163c74e94f14f15213b73b63b74f14315274314f13c74f13c751557b4f1⟩,
⟨106,5,[w 50,w 46,w 12,w 9,w 10,w 161],hints 0x3b63b75274314314f14223b73c13c14f13c73c75153b73c73c742b3c743152d3c75164f157b4f15163b757b3b751643152a4315143c74ee3c74f14e94f15215773b74e94314eb4314ec3c74ec3c74e95105164e9⟩,
⟨106,6,[w 46,w 12,w 9,w 10,w 161,w 21],hints 0x32f4e94e94f15204f14f14e94f13315205213b72713b75774e94e95773315773b74e93b75e96d03b63b74f13b74315204315274e94e95275204eb4314e94315276ce5274314f14314317214315274f14f15274224224313b73b74314223c15273b73c13c74e93c74ec5204ec4ec4e94ec3c75203c75144f14f13c732c3c73c74f13c751432c5154ec3b73b73c74223c73c73b73c74ec42242b3c75603c772143143172156052d3c74313c772332c5105164e94e951627051657b4f14f157b32f57b5164f14f151657751657b3b73b757b57757b5163b73b751654051672143143172154052a51643143157b5145145163c73c75165144ee57b3c73c7⟩,
⟨106,6,[w 26,w 12,w 9,w 144,w 10,w 161,w 21],hints 0x4e64f14f15113b34e63313b23b356f4e666e4f15773b342d4e64ea42d52742d42d4f141f3b33bd3bd42d5c95c942d3c34ec4ec3c34f13c33c35153b33c33c34273c35b55b53c33c342d52d3c35104e64e94e95164f157b4f14003b33b73b751657b57b51646042d4314314073c33c73c7⟩,
⟨106,5,[w 50,w 26,w 12,w 9,w 10,w 465],hints 0x3b34f156f3b342d4f152842d4363b33bd3bd3c34ec4f13c33cb3cb3c34273c342d52d3c35164f157b4f14003b33b73b746042d4314314073c33c73c74f14e64f15113e13b351142d51342d4ec3c34ec3c3516511516521⟩,
⟨106,6,[w 50,w 26,w 12,w 9,w 10,w 161,w 21],hints 0x56f4f14f127456d56f3b33b23b342d52752742d52742d42d4f141f3b33bd3bd3c34ec4ec3c34f13c33c35153b33c33c34273c342d52d3c356f5165162715164f157b4f14003b33b73b746042d4314314073c33c73c74e64e64f17a14f17025773b352742d52742d4ec3c34ec3c351657b51657b⟩,
⟨106,6,[w 26,w 12,w 9,w 10,w 465,w 21],hints 0x7a132f4e64f15114f13b32743b35775115115773313e13b35113b33b37023b35774f14f15777565773b34f13b342d51f42d52751151152751f51342d51142d42d6fc42d5314f14f15316fc52842d4f142d52741f43642d3b33b342d41f3bd5273b33bd3c35113c34ec51f4ec4ec5114ec3c351f3c33c34f13c34ec32c4ec4ec4f14f13c332c3c34ec3b33cb3c341f3cb3c33b33c34ec41f4273c35603c36fc42d42d6fc56052d3c342d3c332f51151151651f51651651151633151f52151632c51657b4f14f157b32c57b5164f14f151640040057b3b33b357b4003b75163b33b75164604606fc42d42d6fc46043151642d43157b4074075163c33c35164073c757b3c33c7⟩,
⟨106,7,[w 26,w 12,w 9,w 10,w 161,w 21],hints 0x32f32f4e64e632f4f15104f132f4f14e64f132f2765105112753b356f3b33315774e64e633157756f5772733b34e63b33883886513b261f3b34f13b361f42d51e42d61f5274e64e661f52751e4ea61f42d4e642d61f52761f52761f42d4f142d61f42d61f42d61f5274f14f161f52741f41f61f42d3b33b361f42d41f3bd61f5273b33bd32f3c34e63c332c4ec51e4ec32f4ec4e64ec32c3c351e3c332f5144f14f132c3c332c3c332f3c34f13c332c51432c51532f4ec3b33b332c3c341f3c332f3c33b33c332c4ec41f42761f3c35603c361f61f42d42d61f61f56052d61f3c342d3c332c32f51051032f5164e64e632c5165104e932f2724e64e932c51632c51632f57b4f14f132c57b32c57b32f5164f14f132c51640040032f57b3b33b332c57b4003b732f5163b33b761f51646046061f61f42d42d61f61f46043161f51642d43132c57b40740732c5163c33c332c5164073c732c57b3c33c7⟩,
⟨106,7,[w 250,w 26,w 12,w 9,w 10,w 21],hints 0x3313b35803b33315764e64e63315765805763313b34e63b369c42d53042d69c5274e64e669c5275304ea69c42d4e642d69c52741f43669c42d3b33b369c42d41f3bd69c5273b33bd32f3c34e63c332c4ec5304f032f4ec4e64ec32c3c35303c332f4ec3b33cb32c3c341f3cb32f3c33b33c332c4ec41f42769c3c35603c369c69c42d42d69c69c56052d69c3c342d3c332c32f51951932f5164e64e632c5165194e932f3314e64e932c51640040032f57a3b33b332c57a4003b732f5163b33b769c51646046069c69c42d42d69c69c46043169c51642d43132c57a40740732c5163c33c332c5164073c732c57a3c33c73885e738851169c4f14e64f132f4f15764f132f32f3b33b332f33157657632f4f13b33b369c4f15274f169c69c42d42d69c69c52752769c4f142d42d32c32c51451532f4f13c33c332f4f15144f132c32c3c33c332f4f15164f132c32c58857b32c32c51651632f4f15884f1⟩,
⟨106,6,[w 418,w 29,w 26,w 12,w 9,w 10,w 21],hints 0x3b256c56e3b242c52752742c4363b23bc3bc3c24ec4ec3c23cb3cb3c24263c242c52d3c256e51651633c3ff3b23b63b645f42c4304304063c23c63c65804f14f156f3d43b23b33b343c42c42d42d3d73c23c33c34f15162544f14e64e65b33b25763b252742c52742c4ec3c24ec3c25166a251657a4f132f4f1388⟩,
⟨106,7,[w 29,w 82,w 26,w 12,w 9,w 10,w 21],hints 0x3b256e3b25b34e64e65b356e3d03b24e63b242c51e42c5274e64e652751e4ea42c4e642c52741e43642c3b23b242c41e3bc5273b23bc3c24e63c24ec51e4ec4ec4e64ec3c251e3c24ec3b23cb3c241e3cb3c23b23c24ec41e4263c25603c25dd42c42c5dd56052d3c242c3c232c5105105164e64e65165104e933c4e64e951632c51633b3b23b232c32c3b651645f45f5dd42c42c5dd45f45f51642c42c32c4064065163c23c251640640632c3c23c227956e56e3314e64e633156e56e33c4e64e669032c3ff3863b23b238645f45f5dd42c42c5dd45f45f38642c42c32c40640632c3c23c232c40640632c3c23c265833b57a38651651632f4e64e64f15104f14f14e64f15d85105114f13d43d45d83b23b232f3d43b34f13b23b34f143c43c5dd42c42c5dd43c42d4f142c42d32c3d73d74f13c23c24f13d73c35d83c23c34f15d84f15d851651632c5d82554f15164f14f15d84f15d838838832f5d832f4f13884f1⟩,
⟨106,5,[w 165,w 259,w 12,w 9,w 10,w 21],hints 0x56d4e95774e94304e94eb4305274304305273c64ee4ee3c64ee3c63c64ee3c643052d3c64e94f14f15214f15745774f143d4304314313d93c63c73c77464e957b4e93b63b64305274305273c64ee3c64ee5e94f157b4f1⟩,
⟨106,5,[w 50,w 46,w 259,w 12,w 9,w 10],hints 0x4363b63c03c03cb3cb3c642a3c643052d3c63d63b63b73b743d4304314313d93c63c73c756d3b657b3b65414305324305153c64ee3c65164f140e3b64e94304eb4304ec3c64ec3c64f14e94f15214e95117464e9⟩,
⟨106,6,[w 46,w 259,w 12,w 9,w 10,w 21],hints 0x3b627c3b65774e94e957733140e3b64e93b64305204305274e94e95275204eb4304e94305274214364303b63b64304213c05273b63c03c64e93c64ec5204ec4ec4e94ec3c65203c64ec3b63cb3c64213cb3c63b63c64ec42142a3c65603c674443043074456052d3c64303c632c4e94e94f15204f14f14e94f15e95205214f13d63d633c3b63b632f3d63b74f13b63b74f143d43d74443043074443d4314f143043132c3d93d94f13c63c64f13d93c732c3c63c732c32c51157b4e94e927b57757757b3b63b657b57757b33c3b63b657b54154174443043074454153257b43043057b51551532f3c63c632f5154ee57b3c63c65e978e51657b4f14f1⟩,
⟨106,6,[w 29,w 46,w 12,w 572,w 9,w 10,w 21],hints 0x3b64e940e3b64304e94eb4304363b63c03c04e95204e95203b64213b64215404305404304e95144e95203b64213b64215144305604303c63c65104e95163b65763b651643054043057a5165145164ee4e94f14f15213d63b63b73b743d43043143132f4f14f15e951b4f14f15154f151632f4f1⟩,
⟨106,5,[w 50,w 29,w 46,w 12,w 9,w 468],hints 0x4363b63c03c03cb3cb3c642a3c643052d3c65163b65404305404305143c65143c63d63b63b73b743d4304314313d93c63c73c74f157a57b4f14e93b640e3b64e94304eb4304ec3c64ec3c64e957a5764e94f14e94f1521⟩,
⟨106,6,[w 29,w 46,w 12,w 9,w 10,w 468,w 21],hints 0x32c4e973c4e927f4e95764e93b63b64304e94eb4305274304305275274304305273c64ec4ec3c64ec3c63c64ec4ec3c63c64ec3c643052d3c656e4e951651657657a6015404305404305143c65143c64e94f14f15214f15e932f4f14f15765774f143d4304314313d93c63c73c74f157a57b4f1⟩
]
def nb20 : Array Node := #[
⟨106,5,[w 50,w 165,w 29,w 46,w 12,w 9],hints 0x3c643052d3c651643052a4305143c64ee3c643d4304314313d93c63c73c74f151656d4f13b64363c03c03cb3cb3c642a57a3b63b63d63b73b74e94304eb4304ec3c64ec3c64e95105164e94f14e94f152140e3b6⟩,
⟨106,6,[w 165,w 29,w 46,w 12,w 9,w 10,w 21],hints 0x2814e95764e94304e94eb4305274304305273c64ec4ec3c64ec3c63c64ec3c643052d3c65104e957457651651643052a4305143c64ee3c64e94f14f15214f15765774f143d4304314313d93c63c73c74f151627b4f16014e973c4e93b63b64305274305273c64ec3c64ec57a5165e94f132f4f1⟩,
⟨106,5,[w 719,w 29,w 12,w 9,w 10,w 21],hints 0x3b64e940e3b64304e94eb4304933b63c03c03c65174e93c63b63c63c642a3c64305603c64e94f14f15213d63b63b73b743d4304314313d93c63c73c74e95164e95103b64213b651643052a4305163c64ee3c65144f157b4f1516⟩,
⟨106,6,[w 29,w 46,w 12,w 9,w 10,w 174,w 21],hints 0x4e95204e95203b64e940e3b64213b64304e94eb4305274304305274933b63c03c03c65204e93c64ec3c63b63c642a3c64305603c65104e92835165166015163b657a3b651643052a43057a3c65163c64e94f14f152132f4f14f15e93d63b63b73b743d4304314313d93c63c73c74f151657b4f1⟩,
⟨106,6,[w 181,w 29,w 46,w 12,w 9,w 10,w 21],hints 0x3b64e940e3b64304e94eb4304933b63c03c04e94ec4ec5263cb3b64ec4ec43052d4305104e95163b657a3b651643052a4305144ec4ee4ee4e94f14f15213d63b63b73b743d4304314314ec4f14f15154f151657b4f133c4e93314e94213b64305274305273c63c657a51657a5165e94f132f4f1⟩,
⟨106,5,[w 267,w 50,w 46,w 12,w 9,w 10],hints 0x4363b73c13c13cb3cb3c742b3c743152d3c75163b757b3b751643152a4315143c74ee3c75773b74e94314eb4314f03c74ec3c74e95195164e93313b74f14315274315153c74f13c74f157b5164f15214f1⟩,
⟨106,6,[w 50,w 29,w 46,w 12,w 9,w 10],hints 0x5274214364303b63b64304213c05273b63c04ec3b63cb3c64213cb3c63b63c64ec42142a3c65603c66d54304306d556052d3c64303c651628151657a3b63b657a27f57a5163b63b65165405166d54304306d554052a51643043057a5145145163c63c65165144ee57a3c63c64f13d63d66c83b63b62713d63b74f13b63b74f143d43d6d54304306d543d4314f143043126a3d93d94f13c63c64f13d93c76c83c63c74f15884f16c851651627c58857b4f15164f173c33140e4e93b63b64e95274e95204304305205274eb4e94304305204ec4ec4e93c63c64e94ec4ec5203c63c64e95164e932c57a5106015165164e957a4e95204f14f14e92864e94e94f14f15206c8521⟩,
⟨106,7,[w 29,w 46,w 12,w 9,w 10,w 21],hints 0x3313b62873b63315764e94e933157633140e3313b64e93b65ed4305204305ed5274e94e95ed5275204eb5ed4304e94305ed5274214365ed4303b63b65ed4304213c05ed5273b63c03313c64e93c632c4ec5204ec3314ec4e94ec32c3c65203c62854ec3b63cb32c3c64213cb2843c63b63c632c4ec42142a5ed3c65603c65ed5ed4304305ed5ed56052d5ed3c64303c632c6a232c5105ed5164e94e928251657651660157a3b63b628057a57657a33c5163b63b65ed5165405165ed5ed4304305ed5ed54052a5ed51643043032c57a51451433c5163c63c627e5165144ee32c57a3c63c65e93314e94e95e94f15204f15e94f14e94f15e95e95205215e94f13d63d65e95e93b63b65e92723d63b75e94f13b63b75ed4f143d43d5ed5ed4304305ed5ed43d4315ed4f14304315e926b3d93d95e94f13c63c65e94f13d93c75e95e93c63c75e94f15884f15e95e95165165e927d58857b5e94f15164f1⟩,
⟨106,6,[w 165,w 29,w 26,w 12,w 9,w 10,w 21],hints 0x56c4e65764e642c4e64ea42c52742c42c5273c24ec4ec3c24ec3c23c24ec3c242c52d3c25104e64e94e951657457651645f42c4304304063c23c63c64e64f14f15114f15765774f143c42c42d42d3d73c23c33c34f15162564f17a84e656e4e63b23b242c52742c5273c24ec3c24ec79251657a5163884f132f4f1⟩,
⟨106,6,[w 50,w 29,w 46,w 26,w 12,w 9,w 10],hints 0x4363b23bc3bc3cb3cb3c24263c242c52d3c23ff3b23b63b645f42c4304304063c23c63c656c3b256e3b254042c54042c5143c25143c25165163d43b23b33b343c42c42d42d3d73c23c33c34f16c82574f14f156e56f4f13d03b24e642c4ea42c4ec3c24ec3c24e632c4e94e94e65107a84e64f14e64f151f⟩,
⟨106,7,[w 29,w 46,w 26,w 12,w 9,w 10,w 21],hints 0x3b228a3b25764e64e65763313d03b24e63b242c51e42c5274e64e652751e4ea42c4e642c52741e43642c3b23b242c41e3bc5273b23bc3c24e63c24ec51e4ec4ec4e64ec3c251e3c24ec3b23cb3c241e3cb3c23b23c24ec41e4263c25603c25ed42c42c5ed56052d3c242c3c232c32c32c3314e64e632c32c4e96013ff3ff6013b23b232c3ff3b633c3b23b65ed45f45f5ed42c42c5ed45f4305ed42c43032c40640632c3c23c232c4063c632c3c23c66a232c5103864e64e628957657638f3b23b238f57657633c3b23b23865405405ed42c42c5ed54054038642c42c32c51451432c3c23c232c51451432c3c23c26653315163865ed51632f4e64e64f151e4f14f14e64f15e951e51f4f13d43d45e93b23b232f3d43b34f13b23b34f143c43c5ed42c42c5ed43c42d4f142c42d32c3d73d74f13c23c24f13d73c35e93c23c34f15e94f15e95e95e932c5e92584f15e94f14f15e94f15e938838832f5e932f4f13884f1⟩,
⟨106,7,[w 706,w 29,w 12,w 9,w 10,w 21],hints 0x3313b656e3b633157651051033157656e5763313b65103b66a243053b4306a25275105106a252753b5126a24305104306a25274214366a24303b63b66a24304213c06a25273b63c032c3c65103c632c4ec53b4ec32c4ec5104ec32c3c653b3c632c4ec3b63cb32c3c64213cb32c3c63b63c632c4ec42142a6a23c65603c66a26a24304306a26a256052d6a23c64303c669e32f51951969e4f15104f169e4f15194f169e69e51051169e4f13d63d669e69e3b63b669e32f3d63b769e4f13b63b76a24f143d43d6a26a24304306a26a243d4316a24f143043169e32c3d93d969e4f13c63c669e4f13d93c769e69e3c63c732c5ed32c4e96a25165104e932c5165b351632c57a3b63b632c57a5b357a6b65163b63b66a25165275166a26a24304306a26a25275276a251643043032c57a4ec4ee32c5163c63c632c5164ec4ec32c57a3c63c669e5164f14f169e58832c57b69e5884f14f169e51669e516⟩,
⟨106,6,[w 29,w 778,w 12,w 9,w 10,w 174,w 21],hints 0x4e65204e65203b24e63d03b24213b242c4e64ea42c52a42c42c52a4913b23bc3bc3c25204e63c24ee3c23b23c24263c242c5603c25104e64e94e97ea5163ff3b23b63b645f42c4304304063c23c63c64e64f14f151132f4f14f16dd3d43b23b33b343c42c42d42d3d73c23c33c34f151657b4f1⟩,
⟨106,6,[w 181,w 29,w 26,w 9,w 10,w 174,w 21],hints 0x4e64ec4ec5243b24e63d03b23cb3cb42c4e64ea42c52742c42c4ec4913b23bc3bc5104e64e94e95144ec4ee4ee3ff3b23b63b645f42c4304304e64f14f15114ec4f14f15153d43b23b33b343c42c42d42d4f151657b4f13c24e656e3c23863c24263c23c252742c3c23c63c64063c23c33c33d73c2⟩,
⟨106,6,[w 29,w 26,w 12,w 9,w 10,w 489,w 21],hints 0x4e64e63b251e5b33b23b25765b33b242c52e52742c42c56056042c4363b23bc3bc3c251e5243c23c24ec5b43c23cb3cb3c24263c242c5603c253b51651652032c5165166013ff3b23b63b645f42c4304304063c23c63c65304f14f151f32f4f14f13883d43b23b33b343c42c42d42d3d73c23c33c34f151657b4f1⟩,
⟨106,7,[w 29,w 26,w 12,w 9,w 10,w 174,w 21],hints 0x33c4e64e633151e51e3314e64e628f51e51e3b256e3b25b34e64e65b356e3d03b24e63b232c66141e3b23863b242c51e42c5274e64e652751e4ea42c4e642c52762c52742c38642c42c62c42c52738652752749149142c3b23b242c4913bc5273b23bc3c24e63c25b451e51e5b44e64e63c251e3c228e6994ec3c23863c228e3b23b23c232c3c232c32c4263c25603c262c42c42c62c5605603c242c3c232c5105105164e64e65165104e92844e64e932c32c32c51638f51651632c51628d38f38f5163ff3ff57a3b23b257a3ff3b65163b23b651645f45f62c42c42c62c45f43051642c43057a4064065163c23c25164063c657a3c23c632f4e64e64f15104f14f14e64f162551051132f62532f4f13884f14f16254f16253883884f13d43d46253b23b232f3d43b34f13b23b34f143c43c62c42c42c62c43c42d4f142c42d32c3d73d74f13c23c24f13d73c36253c23c34f15884f162551651632c58857b4f15164f1⟩,
⟨106,6,[w 29,w 26,w 12,w 649,w 9,w 10,w 21],hints 0x3b256c56e3b242c52752742c4363b23bc3bc4e64e65b33b25763b252742c52742c3c24ec4ec3c23cb3cb3c24263c242c52d3c23c24ec4ec3c256e51651633c3ff3b23b63b645f42c43043057a51651657a4063c23c63c65804f14f156f3d43b23b33b343c42c42d42d32f4f14f13883d73c23c33c34f151657b4f1⟩,
⟨106,6,[w 181,w 233,w 29,w 26,w 9,w 10,w 21],hints 0x3cb4e63d03cb42c4e64ea42c4953cb3bc3cb5174e64e94e940b3cb3b63cb45f42c4304304f04f14f15113db3cb3b33cb43c42c42d42d4f151657b4f15244ec4ec3cb5b03cb4ec42c52742c4ee4ee5144ec5154f14ec4f13c24e65ad3c24263cb3c252742c3c23c63c64063c23c33c33d73c23c24ec7ef3c2⟩,
⟨106,7,[w 181,w 29,w 26,w 12,w 9,w 10,w 21],hints 0x3b256e3b25b34e64e65b356e3d03b24e63b242c51e42c5274e64e652751e4ea42c4e642c52749149142c3b23b242c4913bc5273b23bc2924e64e64ec51e4ec4ec4e64ec32c51e52432c32c3cb28e3b23b24ec32c4ec4ec5604ec69942c42c69956052d4ec42c42c32c5105105164e64e65165104e92854e64e95163ff3ff57a3b23b257a3ff3b65163b23b651645f45f69942c42c69945f43051642c43057a5145145164ec4ec5165144ee57a4ec4ee32f4e64e64f15104f14f14e64f16925105114f13d43d46923b23b232f3d43b34f13b23b34f143c43c69942c42c69943c42d4f142c42d32c4ec4ec4f15144f14f14ec4f16925145154f15884f169251651632c58857b4f15164f129156e56e3314e64e633156e56e33c4e64e65e432c41e3863b23b238642c42c69952752769942c42c38652752762c28e3c23864ec3c232c57a57a38f51651638f57a57a32c5165163886923886924f14f169232f32f3884f14f1⟩,
⟨106,6,[w 29,w 26,w 12,w 9,w 10,w 780,w 21],hints 0x51e4e656e4e656e4e65764e63b23b242c4e64ea42c56042c42c56052742c42c5273c24e44e63c27ef3c23c24ec5b03c23c25763c242c5603c25104e64e94e951657a57a51651657a57a51645f42c4304304063c23c63c64e64f14f15114f138832f4f14f15765774f143c42c42d42d3d73c23c33c34f151657b4f1⟩,
⟨106,6,[w 29,w 26,w 818,w 12,w 9,w 10,w 21],hints 0x56c4e65764e642c4e64ea42c52742c42c5273c24ec4ec3c24ec3c23c24ec3c242c52d3c279d4e656e4e63b23b242c52742c5273c24ec3c24ec5104e64e94e951657a57a51645f42c4304304063c23c63c651633c38f5164e64f14f15114f15765774f143c42c42d42d3d73c23c33c34f138832f4f14f151657b4f1⟩,
⟨106,6,[w 50,w 233,w 29,w 26,w 12,w 9,w 10],hints 0x4363b23bc3bc3cb3cb3c24263c242c5603c23ff3b23b63b645f42c4304304063c23c63c63d43b23b33b343c42c42d42d3d73c23c33c34f151657b4f156c3b256e3b252742c52742c4ec3c257a51657a51656e4f156f4f13d03b24e642c4ea42c4e43c24e63c24e65104e94e94f14e64f15114e651e79d4e6⟩,
⟨106,7,[w 233,w 29,w 26,w 12,w 9,w 10,w 21],hints 0x3b22963b25764e64e65763313d03b24e63b242c55c42c5274e64e652755c4ea42c4e642c52741e43642c3b23b242c41e3bc5273b23bc32c32c4e43314e64e63c232c3c22923b23cb3c241e3cb3c23b23c232c41e4263c25603c26a842c42c6a85605603c242c3c232c5105105164e64e65165104e93314e64e95163ff3ff57a3b23b257a3ff3b65163b23b651645f45f6a842c42c6a845f43051642c43057a4064065163c23c25164063c657a3c23c632f4e64e64f15104f14f14e64f16a45105114f13d43d46a43b23b232f3d43b34f13b23b34f143c43c6a842c42c6a843c42d4f142c42d32c3d73d74f13c23c24f13d73c36a43c23c34f15884f16a451651632c58857b4f15164f15f232c51e3864e64e629557657633c3b23b229457657633c3b23b23865275276a842c42c6a852752738642c42c6353314ec3863c23c232c57a57a32c51651632c57a57a32c5165163886a43886a44f14f16a432f32f3884f14f1⟩,
⟨106,6,[w 26,w 12,w 9,w 144,w 10,w 858,w 21],hints 0x4e64f14f15113b24e63d03b23d43b33b356f4e67904f15773b242c4e64ea42c42c43c42d42d4363b23bc3bc42c5c95c942c3c24ec4ec3c23c23d73c33c33cb3cb3c24263c25b55b53c23c242c52d3c25104e64e94e95164f157b4f13ff3b23b63b651657b57b51645f42c4304304063c23c63c6⟩,
⟨106,6,[w 29,w 26,w 12,w 9,w 10,w 659,w 21],hints 0x4e651e4e651e3b24e63d03b241e3b23b241e42c4e64ea42c42c56056042c4363b23bc3bc4e651e4e651e3c23c23b241e3b241e56042c56042c5104e64e94e965b51651633c3ff3b23b63b645f42c43043057a51651657a4e64f14f151132f4f14f13883d43b23b33b343c42c42d42d5ba4f14f15b54f151657b4f1⟩,
⟨106,6,[w 50,w 29,w 26,w 12,w 9,w 144,w 10],hints 0x56c3b24363b23bc3bc42c56e43842c3cb3cb3c24263c256e3d13c23c242c52d3c23ff3b23b63b651657a57a51645f42c4304304063c23c63c63d43b23b33b34f156e56f4f143c42c42d42d3d73c23c33c34f151657b4f13d03b23864e64e642c4ea42c4ec3c24ec3c24e65104e94e94f14e64f1511⟩,
⟨106,7,[w 29,w 26,w 12,w 9,w 144,w 10,w 21],hints 0x3b229a3b23314e64e63313313d06af29a56e3864e64e666c3315763863b23b242c51e42c5274e64e652751e4ea42c4e642c52741e43642c3b23b242c41e3bc5273b23bc42c5f942c5c83865c85c85f95c842c38642c3c24e63c24ec51e4ec4ec4e64ec3c251e3c24ec3b23cb3c241e3cb3c23b23c24ec41e4263c233c3c25b432c5b45b42995b43c232c3c23c25603c25f942c42c5f956052d3c242c3c23315105105164e64e65165104e93314e64e95163ff3ff57a3b23b257a3ff3b65163b23b651638f51657a33c57a57a38f57a51633c51651645f45f5f942c42c5f945f43051642c43057a4064065163c23c25164063c657a3c23c63314e64e64f15104f14f14e64f15fb5105114f13d43d45fb3b23b22733d43b34f13b23b34f15fb4f15fb3883882985fb32f4f13884f14f143c43c5f942c42c5f943c42d4f142c42d26d3d73d74f13c23c24f13d73c35fb3c23c34f15884f15fb51651625e58857b4f15164f1⟩,
⟨106,6,[w 267,w 50,w 26,w 12,w 9,w 10,w 21],hints 0x56d56f3b342d52752742d4363b33bd3bd3c34ec4ec3c33cb3cb3c34273c342d52d3c356f5165162864003b33b73b746042d4314314073c33c73c74e64e65773b352742d52742d4ec3c34ec3c351657b51657b2744f13313b34f142d52742d5153c34f13c34f157b5164f17024f1⟩,
⟨106,6,[w 29,w 26,w 12,w 718,w 9,w 10,w 21],hints 0x3b24e63d03b242c4e64ea42c4363b23bc3bc4e651e4e656e3b241e3b241e52742c52742c4e64ec4ec5243b241e3b241e4ec42c52d42c3c23c25104e64e94e93ff3b23b63b645f42c43043057a51651657a5144ec4ee4ee4e64f14f15113d43b23b33b343c42c42d42d32f4f14f13884ec4f14f15154f151657b4f1⟩,
⟨106,7,[w 50,w 29,w 26,w 12,w 9,w 10,w 21],hints 0x33133156c33156e56e3b229a3b242c6af42c52756e5275276af52742c56e42c52741e43642c3b23b242c41e3bc5273b23bc3c22963c24ec56e4ec4ec3314ec3c256e3c24ec3b23cb3c241e3cb3c23b23c24ec41e4263c25603c26af42c42c6af56052d3c242c3c233156e56e51633151651656e51633128a2875163ff3ff57a3b23b257a3ff3b65163b23b651645f45f6af42c42c6af45f43051642c43057a4064065163c23c25164063c657a3c23c63315805804f156e4f14f15804f16b156e56f4f13d43d46b13b23b22753d43b34f13b23b34f143c43c6af42c42c6af43c42d4f142c42d26e3d73d74f13c23c24f13d73c36b13c23c34f15884f16b151651625f58857b4f15164f15f929a4e638656e4e663b3315763863b23b23865275276af42c42c6af52752738642c42c32c4ec4ec33c3c23c229d4ec4ec32c3c23c238f51651632c57a57a32c51651638f57a57a3884f14f16b129c32f6b14f14f13886b1388⟩,
⟨106,8,[w 29,w 26,w 12,w 9,w 10,w 21],hints 0x29e3b256e3b23315764e64e633157656e3d029b3b24e63b238642c51e42c3865274e64e638652751e4ea38642c4e642c38652741e43638642c3b23b238642c41e3bc3865273b23bc2973c24e63c232c4ec51e4ec3314ec4e64ec32c3c251e3c22934ec3b23cb32c3c241e3cb2903c23b23c232c4ec41e4263863c25603c238638642c42c38638656052d3863c242c3c232c28c5105103315164e64e632c5165104e928b2884e64e938f5163ff3ff38f57a3b23b232c57a3ff3b627a5163b23b638651645f45f38638642c42c38638645f43038651642c43032c57a40640632c5163c23c232c5164063c632c57a3c23c63882784e64e63884f15104f13884f14e64f13883885105113884f13d43d43883883b23b23882773d43b33884f13b23b33864f143c43c38638642c42c38638643c42d3864f142c42d38826f3d73d73884f13c23c23884f13d73c33883883c23c33884f15884f138838851651632c26058857b32c4f15164f1⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 0,w 3,w 741,w 5],hints 0x4f34a13974a14ad3973975775b339742d4a14a842d42d55555542d41f39739d39d3a14a14a53a13a15ab5ab3a13973a13a14253a142d48b3a14a14b04b04d14b04ff4ff4b03e839739a39a46042d4314313ea3a13a43a43ca4b24b23ca3ca5b85b83ca3b23973983983ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64a14cd3a63a64de5ac3a63b33a63a63973a642d48b3a63c53a63a63a73ef3a63a64b23ca3a6⟩
]
def nb21 : Array Node := #[
⟨107,8,[w 35,w 1,w 7,w 2,w 0,w 3,w 669,w 5],hints 0x37e4f34f33764a14a13764f34f32a04a14a13b256f3b25b34a14a15b356f3d03b24a13b25d580c3973b268a39742d51f42d5284a14a152851f4a842d4a142d52877f52842d68a42d42d77f42d52868a52852848748742d3b23b242d4873bc5283b23bc3a14ce3a14d94a14a14d94ce4a53a14a13a14d97d04d93a13843a13a17403a14d93844d94d93b23b23a137e3a13a13b23a14d937e4d93a148b3a177f42d42d77f48b48b3a142d3a16244a14a14b04ce4b04b04a14b033a4ce4d14b03844b04ff6244ff4ff3844ff4b06244b04b03ff3ff57b3b23b257b3ff3b64b03b23b64b046046077f42d42d77f4604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4a13ca4b24ce4b24b24a14b23ca4ce3ca4b232c4b23ca67e3ca3ca37e3ca4b232c4b24b23b23b23ca4873ca3ca3b23ca4b24874883ca44f3ca77f42d42d77f44f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a65ac4a14a15ac4f34f33a64a13a637e7b74de3a668a3a637e3b23b23a65d53a632c37e3963a648b3a677f42d42d77f48b48b3a642d3a66246243c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a632c4b24b237e3ca3ca3a64b23a6⟩,
⟨107,7,[w 35,w 939,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x39756d56f39742d52852842d41f39739d39d3a14d94d93a13973a13a14253a142d48b3a156f4b04b033a3e839739a39a46042d4314313ea3a13a43a43ca4b24b23ca3b23973983983ca42d42f3ca3d83a13a23a23ca40a3cc3ca4a14a15b339757739752842d52842d4d93a14d93a14b057b4b057b4b23ca4b23ca3a64de4de3a63b33a63a63973a642d48b3a63c53a63a63a73ef3a63a64b23ca3a63a64de4de3a6⟩,
⟨107,8,[w 35,w 938,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3b256f3b25b34a14a15b356f3d03b24a13b242d51f42d5284a14a152851f4a842d4a142d52848748742d3b23b242d4873bc5283b23bc3a14ce3a14d94a14a14d94ce4a53a14a13a14d93b23b23a137e3a13a13b23a14d937e4d93a148b3a17b742d42d7b748b48b3a142d3a168e4a14a14b04ce4b04b04a14b033a4ce4d14b03ff3ff57b3b23b257b3ff3b64b03b23b64b04604607b742d42d7b74604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4a13ca4b24ce4b24b24a14b23ca4ce3ca4b23b23b23ca4873ca3ca3b23ca4b24874883ca44f3ca7b742d42d7b744f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca2a256f56f3764a14a137656f56f37e4a14a170e37e39768a3b239768a42d42d7b748b48b7b742d42d68a48b48b3843a13a17d04d94d97403a13a13844d94d968e57b57b3844b04b038457b57b68e4b04b032c37e32c6803ca3ca68037e6803883ca3ca37e4f34f44de4a14a14de4f34de32c4a14a168437e3b337e3b23b24de37e4de4de48b48b7b742d42d7b748b48b4de42d42d68e68e4fe4de3a13a14de4ff4de68e4b04b068e4ff4ff4de4b04b04de3ca3ca4f14b24b24f13ca3ca4de4b24b237e77f3a64de68a3a6⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 0,w 3,w 540,w 5],hints 0x4a14a156f4f356f4f34ad4ad39739742d4f34f742d55542d42d55552842d42d5283a14d94d93a18283a13a15dc4d93a13a14d93a142d48b3a14f34b04b05534ff4b04b04ff4b057b4c94b046042d4314313ea3a13a43a43ca4b24b23ca3413ca3ca6804b23ca3ca4b23ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64f44f33a67ec3a63a64de4e33a63a65773a642d48b3a63c53a63a63a73ef3a63a64b23ca3a6⟩,
⟨107,7,[w 882,w 35,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x56d4a15774a142d4a14a842d52842d42d5283a14a14a53a14d93a13a14d93a142d48b3a14a14b04b04d14b057b4c94b046042d4314313ea3a13a43a43ca4b24b23ca4b23ca3ca4b23ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64a14de3a64de3a63a64de3a642d48b3a63c53a63a63a73ef3a63a64b23ca3a65be4a156f4a139739742d52842d5283a14d93a14d95c24b05c24b03ca4b23ca4b23a64de3a64de⟩,
⟨107,8,[w 35,w 528,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3975be3975774f34f35775be3d03974f339742d55042d5284f34f35285504f742d4f342d52841f41f42d39739742d41f39d52839739d3a14f33a14d93764d94d94f34d93a137e3a14d93973973a141f3a13a13973a14d941f4253a148b3a17c142d42d7c148b48b3a142d3a16a04f34f34b05504b04b04f34b03765505534b03e83e857b39739757b3e839a4b039739a4b04604607c142d42d7c14604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca5103ca4b24f34b24b25104b23ca4f33ca4b23b23b23ca3973973ca3b23984b23973983ca44f3ca7c142d42d7c144f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca7166554a168a4f34a12a557757737e3973972a457757737e39739768a5285287c142d42d7c152852868a42d42d3844d94d97d33a13a17604d94d93843a13a16a04b04b03844ff4ff3844b04b06a04ff4ff32c4b24b237e3ca3ca32c4b24b23883ca3ca3763764f43764f34f33a66553a637e3b23b33a63973a63a63b23a632c3973973a648b3a67c142d42d7c148b48b3a642d3a66a06a03c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a632c4b24b237e3ca3ca3a64b23a63767874de3a668a3a6⟩,
⟨107,7,[w 35,w 1,w 22,w 2,w 0,w 3,w 96,w 5],hints 0x4e94d14e94d13b64d140e3b639a39a4314d14d44315284314315284453b63c03c03a44d94d93a44d93a43a44d93b63a43a444d3a443148c3a44a14b04ff4b04b04ff4b03b64c93b64b043152b4314b03a44dc3a43ca4d14e93ca4b23ca3b63ca39c3ca4314333ca3da3a43a53a53ca4ff4b03ca3a64de4de3a64de3a63a64de3b73a63a63d63a643148c3a63c93a63a64b04ff3a63a64f13ca3a6⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 0,w 3,w 240,w 5],hints 0x4a14a13974ce4fb3973975775b339742d4ce4d342d42d53753742d41f39739d39d3a14d94d93a13a14ed4ed3a13973a13a14253a142d48b3a14f34b04b04d14ff4b04b04ff3e839739a39a46042d4314313ea3a13a43a43ca4ce4cf3ca3ca4b25b83ca3b23973983983ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64de4de3a63a64f14f13a63b33a63a63973a642d48b3a63c53a63a63a73ef3a63a64f13ca3a6⟩,
⟨107,8,[w 35,w 1,w 7,w 2,w 0,w 3,w 96,w 5],hints 0x3344a14a13764ce4ce3764a14a12a84ce4ce3b256f3b25b34a14a15b356f4ad3b24a13b26807cc3973b268a39742d51f42d5284a14a152851f4a842d4a142d5287ca52842d68a42d42d73342d52868a52852844144142d3b23b242d4413bc5283b23bc3a14ce3a14d94a14a14d94ce4a53a14a13a14d937c4d93a167d3a13a137c3a14d932c4d94d93b23b23a14413a13a13b23a14d94414493a148b3a173342d42d73348b48b3a142d3a161d4a14a14b04ce4b04b04a14b02a74ce4d14ff3844ff4b061d4b04b03844b04ff61d4ff4b03ff3ff57b3b23b257b3ff3b64b03b23b64b046046073342d42d7334604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4a13ca5b84ce4ce5b84a14a13ca4ce3ca6807cf4b23ca68a3ca6803b23b23ca6803ca6806803983ca44f3ca73342d42d73344f42f3ca42d3ca32c3d83d83ca3a13a13ca3d83a232c3a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a64de4a14a14de4f34de3a64a13a64de37e4de3a667d3a63a637e3a64de32c4de4de3b23b33a63d43a63a63b23a64de3d43d43a648b3a673342d42d73348b48b3a642d3a672d61d3c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f132c4f14f13ca3ca3a632c3a6⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 0,w 3,w 346,w 5],hints 0x4ce4a156f4a156f4a14fb4a139739742d4a14a842d53742d42d53752842d42d5283a14a14a53a14ed3a13a14ed4d93a13a14d93a142d48b3a14a14b04b04e94b04ff4ff4b04b057b57b4b046042d4314313ea3a13a43a43ca49f4a13ca8263ca3ca4b25973ca3ca5773ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64a14de3a64f13a63a64f14de3a63a64de3a642d48b3a63c53a63a63a73ef3a63a64f13ca3a6⟩,
⟨107,8,[w 428,w 35,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3975913975774a14a15775914ad3974a139742d53542d5284a14a15285354a842d4a142d52841f41f42d39739742d41f39d52839739d3a14e63a14d94a14a14d94e64a53a14a13a14d93973973a141f3a13a13973a14d941f4253a148b3a17d142d42d7d148b48b3a142d3a169b4a14a14b04e64b04b04a14b03764e64e94b03e83e857b39739757b3e839a4b039739a4b04604607d142d42d7d14604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a437637649f3764a14a13ca32c3ca7c73b23b23ca3973973ca3b239832c3973983ca44f3ca7d142d42d7d144f42f3ca42d3ca32c3d83d83ca3a13a13ca3d83a232c3a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a65103a64de4a14a14de5104de3a64a13a64de3b23b33a63973a63a63b23a64de3973973a648b3a67ee42d42d7d148b48b3a642d3a66c269b3c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f132c4f14f13ca3ca3a632c3a66e032c4ce68a4a14a16805775773343973972aa57757768039739768a5285287d142d42d7ee52852868a42d42d32c4d94d937c3a13a137c4d94d967d3a13a169b4ff4ff3844b04b03844ff4ff69b4b04b07513764b268a3ca3ca32c4de4de37e3a63a637e4de4de67d3a63a6⟩,
⟨107,6,[w 27,w 1,w 22,w 383,w 2,w 0,w 3],hints 0x42239a39f39f39a3a43a44293a443148c3a43b73a63a639a3a643148c3a63c93a63a63a44ff39a5c239a4ff4315414314fe3a44c73a44b03a63b639a39c39c3ca4314333ca3da3a43a53a54df3a63ca3a63ca4b24b23ca40e39a4d14314d44314d93a44d93a44de3a64de3a64d14f34ff4d14b23ca4b23ca⟩,
⟨107,7,[w 1,w 22,w 383,w 2,w 0,w 3,w 5],hints 0x39a2ac39a5774d14d157761740e39a4d139a4315214315284d14d15285214d44314d143152842242243139a39a43142239f52839a39f3a44d13a44d95214d94d94d14d93a45213a44d939a39a3a44223a43a439a3a44d94224293a448c3a481c43143181c48c48c3a44313a43a65533a64de4d14de4de5534de3a64d13a64de3b63b73a639a3a63a63b63a64de39a39a3a648c3a681c43143181c48c48c3a64313a68294fe3c93a63a43a63a64fe3a68203a43a46306304f34ff4d14d14ff5774ff5c239a39a5c25775774ff39a39a4ff5414ff81c43143181c5415414ff43143137a4fe4fe4ff3a43a44ff4fe4c737a3a43a432c82a4b04ff3a63a63ca4e93ca4b24d14b24b24e94b23ca4d13ca4b23b63b63ca39a39a3ca3b639c4b239a39c3ca4513ca81c43143181c4514333ca4313ca4b23da3da3ca3a43a43ca3da3a54b23a43a532e4f14df3ca3a63a63ca4f13ca32e3a63a63ca5163ca4b24ff4b24b25164b23ca4ff3ca⟩,
⟨107,6,[w 27,w 307,w 1,w 22,w 2,w 0,w 3],hints 0x42239a39f39f39a3a43a44293a443148c3a44b039a57b39a4b043152b4314b03a44dc3a43b639a39c39c3ca4314333ca3da3a43a53a53ca4b24b23ca3b73a63a639a3a643148c3a63c93a64ff3a63a64b23ca3a640e39a4d14314d44314d93a44d93a44b04a14b04d14b23ca4b23ca4de3a64de3a6⟩,
⟨107,7,[w 307,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a2ae39a5774d14d157768140e39a4d139a4315214315284d14d15285214d44314d143152842242243139a39a43142239f52839a39f3a44d13a44d95214d94d94d14d93a45213a44d939a39a3a44223a43a439a3a44d94224293a448c3a482a43143182a48c48c3a44313a46636634a14b04d14b04b05774b057b39a39a57b5774c94b039a39a4b05414b082a43143182a54152b4b04314314b04fe4b032c3a43a432c4fe4dc4b03a43a43ca4e93ca4b24d14b24b24e94b23ca4d13ca4b23b63b63ca39a39a3ca3b639c4b239a39c3ca4513ca82a43143182a4514333ca4313ca4b23da3da3ca3a43a43ca3da3a54b23a43a53ca4b03ca4b257b4b24b24b04b23ca57b3ca3a65533a64de4d14de4de5534de3a64d13a64de3b63b73a639a3a63a63b63a64de39a39a3a648c3a682a43143182a48c48c3a64313a681432c3c93a63a43a681c32c4ff3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a6⟩,
⟨107,7,[w 35,w 1,w 22,w 252,w 2,w 0,w 3,w 5],hints 0x39a4d140e39a4314d14d443142239a39f39f3a44d94d93a439a3a43a44293a443148c3a44e94d14e94d13b639a3b639a4514314514313da3a43da3a44a14b04b039a4c939a4b04315414314b03a450a3a44ff4b04e94b24b24d13b639a3b639a4514314514313da3a43da3a43ca3ca4b04b25013a64de4de3a63b73a63a639a3a643148c3a63c93a63a64f14f13a63a64b05163a63a64b24f13a6⟩,
⟨107,6,[w 263,w 35,w 22,w 2,w 0,w 3,w 5],hints 0x3b64d240d3b64314d24d54314453b63c03c03a44da4da3a43b63a43a444d3a443148c3a44a14b04b03b64c93b64b04315414314b03a450a3a43a64de4de3a63b73a63a63d63a643148c3a63c93a63a64b05163a63ca4b24b23ca39c39c3ca3b63ca4334313ca3a53a53a43da3ca4b24b23ca3a63ca3a64b2⟩,
⟨107,6,[w 27,w 35,w 1,w 22,w 2,w 0,w 130],hints 0x42239a39f39f39a3a43a44293a443148c3a44b039a54143154143150a3a450a3a43b639a39c39c3ca4314333ca3da3a43a53a53ca4b24b23ca3b73a63a639a3a643148c3a63c93a63a657b5c23a63a64b23ca3a64d139a40e39a4d14314d44314d93a44d93a44ad4ad5774d14b23ca4b23ca4de3a64de3a6⟩,
⟨107,7,[w 35,w 1,w 22,w 2,w 0,w 3,w 130,w 5],hints 0x3844d18154d12b24d15774d139a39a4314d14d44315284314315285284314315283a44d94d93a44d93a43a44d94d93a43a44d93a443148c3a456f4d14b04b057757b4c954143154143150a3a450a3a43ca4b24b23ca2b13ca3ca6df4b23ca3ca4b23ca4314333ca3da3a43a53a53ca4b24b23ca3a64de4de3a64de3a63a64de4de3a63a64de3a643148c3a63c93a63a657b5c23a63a64b23ca3a6⟩,
⟨107,6,[w 27,w 155,w 35,w 1,w 22,w 2,w 0],hints 0x3a443148c3a44b043152b4314b03a44dc3a43ca4314333ca3da3a43a53a53ca4b24b23ca3a643148c3a63c93a63a64b04ff3a63a64b23ca3a639a42239f39f3a439a3a442957b39a39a3b639c39c3a63b73a639a4d14314d44314d93a44d93a44b04a14b04d14b23ca4b23ca4de3a64de3a640e39a⟩,
⟨107,7,[w 155,w 35,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x2b44d15774d14314d14d44315284314315283a44d94d93a44d93a43a44d93a443148c3a44a14b05755774b04b043152b4314b03a44dc3a43ca4b24b23ca4b23ca3ca4b23ca4314333ca3da3a43a53a53ca4b24b23ca3a64de4de3a64de3a63a64de3a643148c3a63c93a63a64b04ff3a63a64b23ca3a63844d18154d139a39a4315284315283a44d93a44d957b4b03ca4b23ca4b23a64de3a64de⟩,
⟨107,7,[w 27,w 35,w 1,w 22,w 2,w 0,w 3],hints 0x52842242243139a39a43142239f52839a39f4d939a39a3a44223a43a439a3a44d94224293a448c3a481343143181348c48c3a44313a44b02b44b057b39a39a57b2b257b4b039a39a4b05414b082543143181354152b4b04314314b050a4b04ff3a43a44ff50a4dc4b03a43a44b23b63b63ca39a39a3ca3b639c4b239a39c3ca4513ca8134314318134514333ca4313ca4b23da3da3ca3a43a43ca3da3a54b23a43a53ca4b03ca4b24ff4b24b24b04b23ca4ff3ca4de3b63b73a639a3a63a63b63a64de39a39a3a648c3a681343143182548c48c3a64313a68126ad3c93a63a43a63a64ff3a62ae4b04b02ac4ff4ff3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a681537640e4d139a39a4d15284d15214314315215284d44d14314315214d94d94d13a43a44d14d94d95213a43a44d14b04b038457b4a13844b04b04d157b4d14d14b24b24e93ca3ca4e94b24b24d13ca3ca4d14de4de5533a63a65534de4de4d13a63a6⟩,
⟨107,8,[w 35,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x37639a2b639a3765774d14d137657737640e37639a4d139a6ee4315214316ee5284d14d16ee5285214d46ee4314d14316ee5284224226ee43139a39a6ee43142239f6ee52839a39f3763a44d13a43764d95214d93764d94d14d93763a45213a43344d939a39a32c3a44223a43343a439a3a432c4d94224296ee3a448c3a46ee6ee4314316ee6ee48c48c6ee3a44313a43847d23844a16ee4b04d14b02b54b05774b033457b39a39a2b357b5774c93344b039a39a6ee4b05414b07c87c84314316ee6ee54152b6ee4b043143132c4b050a4b03344ff3a43a43344ff50a4dc32c4b03a43a43763ca4e93ca3764b24d14b23764b24e94b23763ca4d13ca6df4b23b63b66df3ca39a39a2a73ca3b639c32c4b239a39c6ee3ca4513ca6ee6ee4314316ee6ee4514336ee3ca4313ca32c4b23da3da32c3ca3a43a432c3ca3da3a532c4b23a43a53343ca4b03ca32c4b24ff4b22b04b24b04b232c3ca4ff3ca3763a65533a63764de4d14de3764de5534de3763a64d13a633a4de3b63b732c3a639a3a633a3a63b63a632c4de39a39a6ee3a648c3a66ee6ee4314316ee7c848c48c6ee3a64313a63846e33843c96ee3a63a43a63343a64ff3a632c2af4b04b033a2ad4ff4ff6853a64b03a632c3a63ca3a632c4f14b24b232c4f13ca3ca32c3a64b23a6⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 0,w 3,w 160,w 5],hints 0x4ce4a13974a14ad3973975775b339742d4a14a842d42d55555542d41f39739d39d3a14a14a53a13a14d95ab3a13973a13a14253a142d48b3a14a14b04b05214b04ff4ff4b03e839739a39a46042d4314313ea3a13a43a43ca4b24b23ca3ca5b85b83ca3b23973983983ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64a14de3a63a64de4de3a63b33a63a63973a642d48b3a63c53a63a63a73ef3a63a64b23ca3a6⟩,
⟨107,8,[w 35,w 1,w 7,w 2,w 0,w 3,w 89,w 5],hints 0x37c4ce4ce3764a14a13764ce4ce2b84a14a139756f3975b34a14a15b356f3d03974a139737c7cd41f39768a39742d51f42d5284a14a152851f4a842d4a142d5287cb52842d68a42d42d74042d52868a52852848748742d39739742d48739d52839739d3a14ce3a15ab4a14a15ab4ce4ce3a14a13a137c7d04d93a168a3a137c3973973a137c3a132c37c4253a148b3a174042d42d74048b48b3a142d3a16244a14a14b04ce4b04b04a14b03344ce4d14b03844b04ff6244ff4ff3844ff4b06244b04b03e83e857b39739757b3e839a4b039739a4b046046074042d42d7404604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4a13ca4b24ce4b24b24a14b23ca4ce3ca4b232c4b23ca6803ca3ca37c3ca4b26804b24b23b23b23ca3973973ca3b23984b23973983ca44f3ca74042d42d74044f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a64de4a14a14de4f34de3a64a13a637c68e68e3a668a3a64de3b23b33a63973a63a63b23a64de3973973a648b3a674042d42d74048b48b3a642d3a673b6243c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a6⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 257,w 0,w 3,w 5],hints 0x39756d56f39742d52852842d41f39739d39d4a14a15b339757739752842d52842d3a14d94d93a13973a13a14253a142d48b3a13a14d94d93a156f4b04b03343e839739a39a46042d43143157b4b04b057b3ea3a13a43a43ca4b24b23ca3b23973983983ca42d42f3ca3ca4b24b23ca3d83a13a23a23ca40a3cc3ca3a64de4de3a63b33a63a63973a642d48b3a63a64de4de3a63c53a63a63a73ef3a63a64b23ca3a6⟩,
⟨107,8,[w 148,w 35,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x39756f3975b34a14a15b356f3d03974a139742d51f42d5284a14a152851f4a842d4a142d52848748742d39739742d48739d52839739d37c4ce4ce4d94a14a14d94ce4a532c4a14a532c37c39437c3973974d937c4d94d948b48b7d042d42d7d048b48b4d942d42d68e4a14a14b04ce4b04b04a14b03344ce4d14b03e83e857b39739757b3e839a4b039739a4b04604607d042d42d7d04604314b042d4314b050a4b04ff4d94d94ff50a4dc4b04d94b03ca4a13ca4b24ce4b24b24a14b23ca4ce3ca4b23b23b23ca3973973ca3b23984b23973983ca44f3ca7d042d42d7d044f42f3ca42d3ca4b24ed4b23ca4d93ca3ca4ed3ca4b24d94b23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a64de4a14a14de4f34de3a64a13a64de3b23b33a63973a63a63b23a64de3973973a648b3a67e242d42d7d048b48b3a642d3a66c168e4fe3a64d93a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a62ba56f56f3764a14a137656f56f37c4a14a16da37c41f68a39739768a42d42d7d048b48b7e242d42d68a48b48b74037c3a168a4d93a168e57b57b3844b04b038457b57b68e4b04b032c37c32c6803ca3ca68037c68067d3ca3ca62437c62468a3a63a6⟩,
⟨107,7,[w 35,w 1,w 7,w 2,w 0,w 3,w 220,w 5],hints 0x4a14a156f4ce56f4ce4ad4ad39739742d4ce4d342d55542d42d55552842d42d5283a14cb4ce3a18283a13a14d95a93a13a15773a142d48b3a14f34b04b04d14ff4b04b04ff4b057b4c94b046042d4314313ea3a13a43a43ca4b24b23ca3413ca3ca6804b23ca3ca4b23ca42d42f3ca3d83a13a23a23ca40a3cc3ca3a64de4de3a64de3a63a64de4de3a63a64de3a642d48b3a63c53a63a63a73ef3a63a64b23ca3a6⟩,
⟨107,7,[w 35,w 1,w 7,w 199,w 2,w 0,w 3,w 5],hints 0x56d4a15774a142d4a14a842d52842d42d5283a14a14a53a14d93a13a14d93a142d48b3a15be4a156f4a139739742d52842d5283a14d93a14d94a14b04b04d14b057b4c94b046042d4314313ea3a13a43a44b05c25c24b03ca4b24b23ca4b23ca3ca4b23ca42d42f3ca3d83a13a23a24b23ca3ca4b23ca40a3cc3ca3a64a14de3a64de3a63a64de3a642d48b3a63c53a64de3a63a64de3a63a73ef3a63a64b23ca3a6⟩,
⟨107,8,[w 131,w 35,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3975be3975774ce4ce5775be3d03974ce39742d55042d5284ce4ce5285504d342d4ce42d52841f41f42d39739742d41f39d52839739d3763764cb3764ce4ce3a137c3a137c3973973a141f3a13a13973a132c41f4253a148b3a17d342d42d7d348b48b3a142d3a16a04f34f34b04ce4b04b04f34b03764ce4d14b03e83e857b39739757b3e839a4b039739a4b04604607d342d42d7d34604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4e63ca4b24ce4b24b24e64b23ca4ce3ca4b23b23b23ca3973973ca3b23984b23973983ca44f3ca7d342d42d7d344f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a64de4ce4de4de4f34de3a64ce3a64de3b23b33a63973a63a63b23a64de3973973a648b3a67fc42d42d7d348b48b3a642d3a66c36a03c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a66f437c4a168a4ce4a12bd57757737c3973972bc57757737c39739768a5285287d342d42d7fc52852868a42d42d7603764d968a3a13a16a04b04b03844ff4ff3844b04b06a04ff4ff32c4b24b237c3ca3ca32c4b24b267d3ca3ca63037663068a3a63a6⟩,
⟨107,8,[w 35,w 1,w 7,w 2,w 0,w 150,w 3,w 5],hints 0x3976893976894a14a16896894ad7d468956f68a4a14a17ce37657768a39739742d51f42d5284a14a152851f4a842d4a142d52841f41f42d39739742d41f39d52839739d42d7c942d5c968a5c95c97075c942d68a42d3a14ce3a14d94a14a14d94ce4a53a14a13a14d93973973a141f3a13a13973a14d941f4253a137c3a15ab32c5ab5ab37c5ab3a132c3a13a148b3a170742d42d70748b48b3a142d3a15f74a14a14b04ce4b04b04a14b03764ce4d14b03e83e857b39739757b3e839a4b039739a4b03844b057b5f757b57b38457b4b05f74b04b046046070742d42d7074604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4a13ca4b24ce4b24b24a14b23ca4ce3ca4b23b23b23ca3973973ca3b23984b23973983ca6803ca5b832c5b85b86805b83ca32c3ca3ca44f3ca70742d42d70744f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a64de4a14a14de4f34de3a64a13a64de3b23b33a63973a63a63b23a64de3973973a637e3a65ac32c5ac5ac37e5ac3a66553a63a648b3a670742d42d70748b48b3a642d3a66f85f73c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a6⟩,
⟨107,8,[w 27,w 35,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x37637656d68956f56f39768939742d7d442d52856f5285287d452842d56f42d52841f41f42d39739742d41f39d52839739d3a15be3a14d956f4d94d95be4d93a156f3a14d93973973a141f3a13a13973a14d941f4253a148b3a17d442d42d7d448b48b3a142d3a16ad56f56f4b06ad4b04b056f4b03766ad2b64b03e83e857b39739757b3e839a4b039739a4b04604607d442d42d7d44604314b042d4314b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca5913ca4b256f4b24b25914b23ca56f3ca4b23b23b23ca3973973ca3b23984b23973983ca44f3ca7d442d42d7d444f42f3ca42d3ca4b23d83d83ca3a13a13ca3d83a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a65be3a64de56f4de4de5be4de3a656f3a64de3b23b33a63973a63a63b23a64de3973973a648b3a67d442d42d7d448b48b3a642d3a66c46ad3c53a63a13a63a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a67076894a168a56f4a176468957768a39739768a5285287d442d42d7fe52852868a42d42d32c4d94d937c3a13a137c4d94d932c3a13a16ad4b04b038457b57b3844b04b06ad57b57b6804b24b23343ca3ca3414b24b26803ca3ca32c4de4de37e3a63a637e4de4de5d53a63a6⟩
]
def nb22 : Array Node := #[
⟨107,9,[w 35,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x2c039756f3973765774a14a137657756f4ad2bf3974a139768a42d51f42d68a5284a14a168a52851f4a868a42d4a142d68a52841f41f68a42d39739768a42d41f39d68a52839739d2be3a14ce3a13764d94a14a13764d94ce4a532c3a14a13a12bb4d939739732c3a141f3a12b93a13973a132c4d941f42568a3a148b3a168a68a42d42d68a68a48b48b68a3a142d3a13843844a14a13844b04ce4b03844b04a14b03842b74ce4d13844b03e83e838457b39739738457b3e839a3844b039739a68a4b046046068a68a42d42d68a68a46043168a4b042d4313844b03ea3ea3844ff3a13a13844ff3ea3a43844b03a13a42ab3ca4a13ca3764b24ce4b23764b24a14b232c3ca4ce3ca6804b23b23b26803ca3973972a93ca3b239832c4b239739868a3ca44f3ca68a68a42d42d68a68a44f42f68a3ca42d3ca32c4b23d83d832c3ca3a13a132c3ca3d83a232c4b23a13a23843ca4b03ca38440a4ff40a38440a4b03cc3843ca4ff3ca2a63a64f33a63764de4a14a13764de4f34de32c3a64a13a62a34de3b23b332c3a63973a62a13a63b23a632c4de39739768a3a648b3a668a68a42d42d68a68a48b48b3763a642d3a63843843843c53843a63a13a63843a64ff3a63843ef4b03a73843ef4ff3ef3843a64b03a632c3a63ca3a632c4f14b24b232c4f13ca3ca32c3a64b23a6⟩,
⟨107,7,[w 27,w 6,w 1,w 22,w 2,w 159,w 0,w 3],hints 0x42139a39f39f39a42139a42145043045043039a3c839a4213c843048c3c83a43a44af39a57a39a4af43052a43057a4af4af57a4af3c84b43c83b639a39c39c3ca4304503ca4b13ca3c83ca3a53ca4ff4af3ca39a3a63a63b73a64304313a66ae3a63a66ad3da3a63a63c93a64af4b03a63a63ca4df3a640e39a4d14304d44305204d14d15204ed3c84d13c84af4a04af4d14d13ca4d23ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 22,w 2,w 159,w 0,w 3,w 5],hints 0x39a2c239a5764d14d157661440e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f6144d14d13765205203764d14d161452052060539a39a32c42142133439a39a6054214216074504506e54304307264504506074304303c84d13c84ed5204ed4ed4d14d13c85203c84ed39a39a3c84213c83c839a39a4ed4214213c848c3c872643043072648c48c3c84303c85ed6e83a43c86073a47276114a04af4d14af4af5764af57a39a39a57a5764b64af39a39a4af5404af7264304306e554052a4af43043057a32c57a4af3344af4af32e4af57a32c57a4af32c4af4ff3c83c84ff3344b44af3c83c83ca4e93ca5b84d14d15b84e94d23ca4d13ca7393b63b63ca39a39a3ca3b639c38a39a39c3ca4503ca7264304307264504503ca4303ca5ed6ef4b13ca6073ca5ed3c83c83ca5ed3ca38a38a3a53ca4af3ca38a4ff4ff3344af4af3ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a672643043072643d4313a64303a632c6113853a63843a63a66113a661138438432c3da3da3a63c83a63a63da3a66113c83c93a64c23a66114af4af32f4c24b03a64af3a63a66113a64f13ca3ca4f16114df3a63ca3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 159,w 0,w 150,w 3,w 5],hints 0x3974a04ac56e4a057639742c4a04a742c41e39739d39d42c5c85c842c4a051e4a051e39741e39741e39232c63860c44e42c44e42c3c44a04a43c43973c439741e3c45b65b63c43c442c48b3c43a13a14a04af4af4d13e839739a39a4af57a57a4af45f42c43043057a4af4af57a4083c43c83c83ca4ce4a03ca3b23973983983ca5b85b83ca3ca42c44e3ca4b13ca3c43ca3a23ca40a3cc3ca3a64a04a13a63973a63a63b33a65ac5ac3a63a642c42d3a65f83a63a65f73d83a63a63c53a63ef3a73a63a63ca4df3a6⟩,
⟨107,8,[w 27,w 6,w 1,w 7,w 2,w 159,w 0,w 3,w 5],hints 0x56c56e39742c52752742c41e39739d39d59056e59056e39741e39741e44e42c44e42c3c44ed4ed3c43973c439741e3c442c48b3c43a13a156e4af4af2c23e839739a39a45f42c43043057a4af4af57a4083c43c83c83ca56e5903ca3b23973983983ca42c44e3ca4b13ca3c43ca3a23ca40a3cc3ca3a64de4de3a63973a63a63b33a642c42d3a66ae3a63a66ad3d83a63a63c53a63ef3a73a63a63ca4df3a64a04a057639752742c52742c32c38e38e32c4ed3c44ed3c44af57a4af57a6383ca38e3ca4de3a64de3a6⟩,
⟨107,9,[w 6,w 1,w 7,w 2,w 159,w 0,w 3,w 5],hints 0x2c539756e3976145764a04a061457656e4ac2c43974a039762842c51e42c6285274a04a062852751e4a762842c4a042c62852741e41e62842c39739762842c41e39d62852739739d38e38e4a04a038e37651e51e38e38e4a04a038e32c51e51e63839239739738e32c41e41e38e38e39739732c39241e41e62839144e44e62862842c42c62862844e44e62839142c42c37c3c44ce3c46144ed4a04a06144ed4ce4a432c3c44a03c437c4ed39739732c3c441e3c437c3c439739732c4ed41e41e6283c448b3c462862842c42c62862848b48b6283c442c3c438638665d3a16283c43913a16116114a04a06114af4ce4af6114af4a04af6112c34ce4d16114af3e83e861157a39739761157a3e839a6114af39739a6284af45f45f62862842c42c62862845f4306284af42c43061157a38457a6114af6114af6114af3844af61157a61157a6114af4084086114ff3c43c46114ff4083c86114af3c43c838a3ca4a03ca38a5b84ce4ce38a5b84a04a038a3ca4ce3ca6386383b23b26383ca39739738a3ca3b239838a38a3973986283ca44e3ca62862842c42c62862844e44e6283ca42c3ca3863866954b16283ca3913ca3863863c43c43863ca3863ca38a38a38a3a26113ca4af3ca61140a4ff40a61140a4af3cc6113ca4ff3ca6113a64b83a66114de4a04a06114de4b84a16113a64a03a66114de3973976113a63b23a66113a63973a66114de3b23b36283a643c3a662862842c42c62862843c42d6283a642c3a661132c6113856113a63843a66113a66113a661161138438461132c3d83d86113a63c43a66113a63d83a66116113c43c56113a64c23a66113ef4af3ef6113ef4c23a76113a64af3a66113a66113a66114f13ca3ca6114f16114df6113a63ca3a6⟩,
⟨107,7,[w 27,w 6,w 1,w 22,w 2,w 0,w 3,w 96],hints 0x39a39a5274304305274443b63c03c04d93a43a44d93b63a43a444c3a44304353a44ff4af4af4ff4af3b657a3b64af43052a4304af3a44dc3a44b13ca3b63ca39c3ca4304323ca3c83a43a53a53ca4ff4af3ca4de3a63a64de3d63a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4f13a64d14e94e94d140e3b64d14304d44304d93a44d93a44af4a04af4d14d13ca4e93ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 22,w 2,w 0,w 3,w 96,w 5],hints 0x6004e94e93764d14d15f44e94e961a4d14d13b62c73b65b34d14d15b361a40e3b64d13b66056e939a3b660739a4305204305274d14d15275204d44304d14305276e65274306074304307304305276075275274444444303b63b64304443c05273b63c03a44d13a44d95204d94d94d14d93a45203a44d93344d93a46063a43a46003a44d96064d94d93b63b63a44443a43a43b63a44d944444c3a448c3a473043043073048c4353a44303a473461d4a04af4d14af4ff3444ff4af6004af4af6004af4ff3344ff4af3444af57a3b63b657a6004b64af3b63b64af5404af73043043073054052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a43ca4e93ca5b84d14d15b84e94e93ca4d13ca6056f04b13ca6073ca6053b63b63ca6053ca60560539c3ca4503ca7304304307304504323ca4303ca73a3c83c83ca3a43a43ca3c83a538a3a43a53ca4af3ca38a4ff4ff6004af4af3ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de61d4de3a63843a63a661d3a64de3844de4de3d63d63a63b63a63a63d63a64de3b63b73a643d3a673043043073043d4313a64303a62a73a43a43a63c83a63a63a43a661d3c83c93a64c23a661d4af4af3444c24b03a64af3a63a661d3a64f13ca3ca4f161d4f13a63ca3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 96,w 89,w 5],hints 0x4ce4a04ce4a04a04ce4a04ce80d80b77b7753b24a03d03b24403b239739742c4a04a742c52742c42c52752742c42c5274913b23bc3bc3a14a04ce3a14d93a137c3a13a16393b23a14483a142c4343a14a04af4af4d14af4ff4ff4af4ff4af4af4ff3ff3b23b63b645f42c4304303ea3a13a43a43ca4ce4a03ca6693ca3ca3924b13ca3b23ca3983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64a04a13a661e3a63a661d4de3a63a64de3d43a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4f13a6⟩,
⟨107,8,[w 148,w 6,w 1,w 7,w 2,w 0,w 3,w 96,w 5],hints 0x4a04ce4a04ce3b24a03d03b239739742c4a04a742c52742c42c5274913b23bc3bc4ce4a04a44a44d94ed4ed4d93ae3b24d948b42c48b42c4a04af4af4d14ff4af4af4ff3ff3b23b63b645f42c4304304af4d94dc4af3ca4ce4a03ca4b13ca3b23ca3983ca42c42e3ca4ed3ca3ca4d93ca40a3cc3ca3a64a04a13a64de3a63a64de3d43a63a63b33a642c42d3a64d93a63a64fe3a63ef3a73a63a63ca4f13a656e4a056e4a05f53914403b242c48b42c48b3a13a157a4af57a4af5f53ca3923ca61d3a661e3a6⟩,
⟨107,8,[w 707,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x39756e3975b34a04a05b356e4ac3974a039742c51e42c5274a04a052751e4a742c4a042c52744044042c39739742c44039d52739739d37c4ce4ce4d94a04a04d94ce4d932c4a04a04d939739732c44039437c3973974d94404404d948b48b80642c42c80648b48b4d942c42c7e94a04a04af4ce4af4af4a04af3344ce4d14af3e83e857a39739757a3e839a4af39739a4af45f45f80642c42c80645f4304af42c4304af4fd4af4ff4d94d94ff4fd4dc4af4d94af3ca4a03ca5b84ce4ce5b84a04a03ca4ce3ca6ab3b23b23ca3973973ca3b23986ab3973983ca44e3ca80642c42c80644e42e3ca42c3ca6ac6ac4ec3ca4d93ca3ca6ac3ca6ac4d94d93ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de3973973a63b23a63a63973a64de3b23b33a643c3a680642c42c80643c42d3a642c3a637c4d94d93a64fd3a63a64d93a67e94fd4fe3a64c23a63ef4af3ef3ef4c23a73a64af3a63a67e93a64f13ca3ca4f17e94df3a63ca3a63554a04a03764ce4ce3764a04a037c4ce4ce60344041e80b39739777c4404406b839739739142c42c80648b48b80642c42c39148b48b77b38e3a13914d93a17e94af4af3844ff4ff3844af4af7e94ff4ff5e06ac4b17b63ca3ca76d6ab76d65d3ca3ca3847e93847e93a63a67e937c3853843a63a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 150,w 3,w 96,w 5],hints 0x4a04ce4a04ce3b24a04ac39739756e4a06773915b33b242c4a04a742c52742c42c5274403b23bc3bc42c5c85c842c3a14a04a43a14d93a13a14d93b23a13a14483a15ab5ab3a13a142c4343a14a04af4af4d14ff4af4af4ff3ff3b23b63b64af57a57a4af45f42c4304303ea3a13a43a43ca4ce4a03ca4b13ca3b23ca3983ca5b85b83ca3ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64a04a13a64de3a63a64de3d43a63a63b33a65ac5ac3a63a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4f13a6⟩,
⟨107,7,[w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 240],hints 0x39756c56e39742c53653642c41e39739d39d3a14ed4ed3a13973a13a14243a142c4343a14ff4af4af4ff3e839739a39a45f42c4304303ea3a13a43a43ca4b15703ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64f14f13a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4f13a64a04a03914ce4fb3974ce42c4d342c4d93a14d93a14af4f34af4d14ce3ca4cf3ca4de3a64de3a6⟩,
⟨107,8,[w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 96,w 5],hints 0x56e38d56e2cd58e56e3b239739742c52752742c52742c42c5274403b23bc3bc3a14d94d93a14d93a13a14d93b23a13a14483a142c4343a156e4af4af2c74ff4af4af4ff3ff3b23b63b645f42c4304303ea3a13a43a43ca56e5703ca4b13ca3b23ca3983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a64de3a63a64de3d43a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4f13a64a04a077d7bc7857145b33b252742c52742c4d93a14d93a14af57a4af57a3923ca6443ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 240,w 5],hints 0x7bc38e4a03914ce4a03972cd3975b34ce4ce5b35f04fb3974ce3973977143975b36765765b37765b339760b39742c51e42c5274ce4ce52751e4d342c4ce42c42c71042c53639153653671053642c39142c52741e41e42c39739742c41e39d52739739d3a14ce3a14d951e4d94d94ce4d93a151e3a13a137c3a14ed6744ed4ed37c4ed3a16093a14d93973973a141e3a13a13973a14d941e4243a148b3a171042c42c71048b4343a142c3a16fb4f34f34af4ce4af4af4f34af61a4ce4d14ff3844ff4af6fb4af4af3844af4ff6fb4ff4af3e83e857a39739757a3e839a4af39739a4af45f45f71042c42c71045f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca5fd3ca5b84ce4ce5b85fd4cf3ca4ce3ca3ca7173ca5b86734b15b876c5b83ca6043ca60c3b23b23ca3973973ca3b239860c3973983ca44e3ca71042c42c71044e42e3ca42c3ca7113c43c43ca3a13a13ca3c43a25fd3a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a63a66fb3a64f13844f14f16fb4f13a63843a64de3973973a63b23a63a63973a64de3b23b33a643c3a671042c42c71043c42d3a642c3a62a83a13a13a63c43a63a63a13a66fb3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a66fb3a64f13ca3ca4f16fb4f13a63ca3a6⟩,
⟨107,9,[w 6,w 1,w 7,w 2,w 0,w 3,w 96,w 5],hints 0x38e38e4a04a038e3764ce4ce38e38d4a04a038e2cf4ce4ce2ce3b256e3b261a5b34a04a061a5b356e4ac2cc3b24a03b23923926673976343b239139763442c51e42c6345274a04a063452751e4a763442c4a042c63452763452763442c39142c63442c63442c63452739152763452744044063442c3b23b263442c4403bc6345273b23bc3443a14ce3a161a4d94a04a061a4d94ce4a432c3a14a03a138e4d92cb4d96393a13933a138e3a138e3a138e4d93934d92ca4d93b23b232c3a14403a12c93a13b23a132c4d94404486343a148b3a163463442c42c63463448b4346343a142c3a161d61d4a04a061d4af4ce4af61d4af4a04af61d2c84ce4d161d4ff3844ff61d4af61d4af61d4af3844af61d4ff61d4ff61d4af3ff3ff61d57a3b23b261d57a3ff3b661d4af3b23b66344af45f45f63463442c42c63463445f4306344af42c43061d4af3ea3ea61d4ff3a13a161d4ff3ea3a461d4af3a13a438a3ca4a03ca38a5b84ce4ce38a5b84a04a038a3ca4ce3ca3923926a74b16343ca3913ca3923923b23b23923ca3923ca3923923923986343ca44e3ca63463442c42c63463444e42e6343ca42c3ca6396393c43c46393ca3a13a138a3ca3c43a238a38a3a13a261d3ca4af3ca61d40a4ff40a61d40a4af3cc61d3ca4ff3ca61d3a64b83a661d4de4a04a061d4de4b84a161d3a64a03a661d4de61d4de61d3a63843a661d3a661d3a661d4de3844de61d4de3d43d461d3a63b23a661d3a63d43a661d4de3b23b36343a643c3a663463442c42c63463443c42d6343a642c3a661d2a93a13a161d3a63c43a661d3a63a13a661d61d3c43c561d3a64c23a661d3ef4af3ef61d3ef4c23a761d3a64af3a661d3a661d3a661d4f13ca3ca61d4f161d4f161d3a63ca3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 640,w 0,w 3,w 5],hints 0x3975903975764a04a05765904ac3974a039742c53442c5274a04a05275344a742c4a042c52741e41e42c39739742c41e39d52739739d7134ce4ce6754a04a06424ce4ce7be4a04a06ab39739735541e41e37c3973975f541e41e39148b48b77342c42c77348b48b39142c42c6484ce4ce4d94a04a04d94ce4d96484a04a04d93973975ab41e41e5ab3973974d941e41e4d948b48b77342c42c77348b48b4d942c42c38e7bb3a14d93913a17524a04a04af4ce4af4af4a04af6484ce4d14af3e83e857a39739757a3e839a4af39739a4af45f45f77342c42c77345f4304af42c4304af3844af4ff7524ff4ff3844ff4af7524af4af4fd4af4ff4d94d94ff4fd4dc4af4d94af3ca4a03ca5b84ce49e5b84a04a03ca4ce3ca76f3b23b23ca3973973ca3b23986333973983ca44e3ca77342c42c77344e42e3ca42c3ca38e8028023ca65d3ca3ca7843ca6415e04b16416414ec3ca4d93ca3ca6413ca6414d94d93ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de3973973a63b23a63a63973a64de3b23b33a643c3a677342c42c77343c42d3a642c3a637c7523853a63843a63a67523a675238438437c4d94d93a64fd3a63a64d93a67524fd4fe3a64c23a63ef4af3ef3ef4c23a73a64af3a63a67523a64f13ca3ca4f17524df3a63ca3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 346,w 5],hints 0x71456e4ce6764a04a064356e56e7bf4a04a064e56e56e5764a04a057656e4fb5f04a04a038e7bc39757639139742c53442c5274a04a05275344a742c4a042c53678053642c39142c42c78042c53639153652778052742c57642c42c78042c5275765273a14e63a14d94a04a04d94e64a43a14a03a14ed37c4ed3a166a3a13a137c3a14ed5f64ed4d93344d93a15763a13a13343a14d95764d93a148b3a178042c42c78048b4343a142c3a17614a04a04af4e64af4af4a04af64e4e64e94af3844af4ff7614ff4ff3844ff4af7614af4af5764af57a76157a57a57657a4af7614af4af45f45f78042c42c78045f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca5b856e49e5b84a04a03ca56e3ca38e8038033ca6673ca3ca7853ca6445f14b16446445963ca5763ca3ca6443ca6445765763ca44e3ca78042c42c78044e42e3ca42c3ca7823c43c43ca3a13a13ca3c43a263d3a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64f17614f13a63843a63a67613a64f13844f14de5854de3a65763a63a65853a64de5764de3a643c3a678042c42c78043c42d3a642c3a62aa3a13a13a63c43a63a63a13a67613c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a67613a64f13ca3ca4f17614f13a63ca3a6⟩,
⟨107,9,[w 428,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3763975903973765764a04a03765765904ac3763974a03976b942c53442c6b95274a04a06b95275344a76b942c4a042c6b952741e41e6b942c3973976b942c41e39d6b952739739d3763a14e63a13764d94a04a03764d94e64a43763a14a03a13344d939739732c3a141e3a13343a13973a132c4d941e4246b93a148b3a16b96b942c42c6b96b948b4346b93a142c3a169b69b4a04a069b4af4e64af69b4af4a04af69b3764e64e969b4af3e83e869b57a39739769b57a3e839a69b4af39739a6b94af45f45f6b96b942c42c6b96b945f4306b94af42c43069b4af3ea3ea69b4ff3a13a169b4ff3ea3a469b4af3a13a438a38a38a49e38a38e4a04a038a3ca38a3ca6bf6bf3b23b26bf3ca39739738a3ca3b239838a38a3973986b93ca44e3ca6b96b942c42c6b96b944e42e6b93ca42c3ca6bc6bc3c43c46bc3ca3a13a138a3ca3c43a238a38a3a13a269b3ca4af3ca69b40a4ff40a69b40a4af3cc69b3ca4ff3ca69b3a64b83a669b4de4a04a069b4de4b84a169b3a64a03a669b4de39739769b3a63b23a669b3a63973a669b4de3b23b36b93a643c3a66b96b942c42c6b96b943c42d6b93a642c3a669b2ab3a13a169b3a63c43a669b3a63a13a669b69b3c43c569b3a64c23a669b3ef4af3ef69b3ef4c23a769b3a64af3a669b3a669b3a669b4f13ca3ca69b4f169b4f169b3a63ca3a638a60438a4ce6b93914a04a038e39257657638e38e39739738e2d25765766bf3923973976b93915275276b96b942c42c6b96b95275276b939142c42c38e3934d94d938e38e3a13a138e2d14d94d96bc3933a13a169b69b4ff4ff69b3844af4af69b3844ff4ff69b69b4af4af38a64038e4b16b93913ca3ca69b3844de4de69b69b3a63a669b69b4de4de69b3843a63a6⟩,
⟨107,6,[w 27,w 180,w 1,w 127,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a439a3a63a63b73a64304313a63a43a63a63c93b639a39c39c3ca4304323ca3c83a43a53a53ca3a64b23a64b039a57b39a4b04305324304dc3a44af3a64b23ca4b23ca40e39a4d14304d44304d93a44d93a44de3a64de3a64b23ca4b23ca4b04a14b04d1⟩,
⟨107,7,[w 180,w 1,w 127,w 2,w 0,w 3,w 5],hints 0x39a2d439a5774d14d157767f40e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a464b43043064b48c4353a44303a43a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a664b43043064b43d4313a64303a667f3a43a43a63c83a63a63a43a65d23c83c93ca4e93ca4b24d14b24b24e94b23ca4d13ca4b23b63b63ca39a39a3ca3b639c4b239a39c3ca4503ca64b43043064b4504323ca4303ca4b23c83c83ca3a43a43ca3c83a54b23a43a53ca4f13ca4b23a63a64b24f14b23ca3a63a65eb32c4a14b04d14b04b05774b057b39a39a57b5774ca4b039a39a4b05414b064b43043064b5415324b043043063067f4dc4b03a43a45eb5d24af4b03a63a657b4b24b24b03ca3ca4b04b24b257b3ca3ca⟩,
⟨107,6,[w 27,w 1,w 22,w 127,w 2,w 0,w 130],hints 0x42139a39f39f39a3a43a44283a44304353a439a3a63a63b73a64304313a63a43a63a63c94b039a5414305414304fe3a44fe3a457a3a63b639a39c39c3ca4304323ca3c83a43a53a53ca3a64b23a63ca4b24b23ca4d139a40e39a4d14304d44304d93a44d93a44de3a64de3a64ad4ad5774d14b23ca4b23ca⟩,
⟨107,7,[w 1,w 22,w 127,w 2,w 0,w 3,w 130,w 5],hints 0x3844d18174d12d64d15774d139a39a4304d14d44305274304305275274304305273a44d94d93a44d93a43a44d94d93a43a44d93a44304353a43a64de4de3a64de3a63a64de4de3a63a64de3a64304313a63a43a63a63c956f4d14b04b057757b4ca5414305414304fe3a44fe3a457a3a63ca4b24b23ca3383ca3ca7654b23ca3ca4b23ca4304323ca3c83a43a53a53ca3a64b23a63ca4b24b23ca⟩,
⟨107,6,[w 27,w 155,w 1,w 22,w 127,w 2,w 0],hints 0x3a44304353a43a64304313a63a43a63a63c94b04305324304b03a44dc3a44af3a63ca4304323ca3c83a43a53a53ca3a64b23a63ca4b24b23ca39a42139f39f3a439a3a44283a639a3a63b757b39a39a3b639c39c4d14304d44304d93a44d93a44de3a64de3a64b04a14b04d14b23ca4b23ca40e39a⟩,
⟨107,7,[w 155,w 1,w 22,w 127,w 2,w 0,w 3,w 5],hints 0x2d84d15774d14304d14d44305274304305273a44d94d93a44d93a43a44d93a44304353a43a64de4de3a64de3a63a64de3a64304313a63a43a63a63c94a14b05755774b04b04305324304b03a44dc3a44af3a63ca4b24b23ca4b23ca3ca4b23ca4304323ca3c83a43a53a53ca3a64b23a63ca4b24b23ca3844d18174d139a39a4305274305273a44d93a44d93a64de3a64de57b4b03ca4b23ca4b2⟩,
⟨107,7,[w 27,w 1,w 22,w 127,w 2,w 0,w 3],hints 0x52742142143039a39a43042139f52739a39f4d939a39a3a44213a43a439a3a44d94214283a448c3a481843043081848c4353a44303a44de39a39a3a63b63a63a639a3a64de3b63b73a643d3a681843043081843d4313a64303a62ae3a43a43a63c83a63a63a43a67de3c83c94b02d84b057b39a39a57b2d657b4b039a39a4b05414b08184304308185415324b04304304b04fe4b02d43a43a467f4fe4dc4b03a43a46ad81f4af4b03a63a64b23b63b63ca39a39a3ca3b639c4b239a39c3ca4503ca8184304308184504323ca4303ca4b23c83c83ca3a43a43ca3c83a54b23a43a53ca4f13ca4b23a63a64b24f14b23ca3a63a63ca4b03ca4b257b4b24b24b04b23ca57b3ca81767f40e4d139a39a4d15274d15204304305205274d44d14304305204d94d94d13a43a44d14d94d95203a43a45204de4de4d13a63a64d14de4de5203a63a64d14b04b038457b4a13844b04b04d157b4d14d14b24b24e93ca3ca4e94b24b24d13ca3ca⟩,
⟨107,8,[w 1,w 22,w 127,w 2,w 0,w 3,w 5],hints 0x37639a2da39a67f5774d14d167f57737640e37639a4d139a7674305204307675274d14d17675275204d47674304d143076752742142176743039a39a76743042139f76752739a39f3763a44d13a467f4d95204d967f4d94d14d93763a45203a43344d939a39a32f3a44213a43343a439a3a432f4d94214287673a448c3a476776743043076776748c4357673a44303a43843a64d13a63844de5204de3844de4d14de3843a65203a632f4de39a39a33a3a63b63a632f3a639a3a633a4de3b63b77673a643d3a676776743043076776743d4317673a64303a632f2af3a43a432f3a63c83a66643a63a43a66a16a13c83c93843843844a17674b04d14b02d94b05774b033457b39a39a2d757b5774ca3344b039a39a7674b05414b07677674304307677675415327674b043043032f4b04fe4b03342d53a43a467f67f4fe4dc32f4b03a43a43843847aa4af7674b03a63a63763ca4e93ca62f4b24d14b23764b24e94b262f3ca4d13ca7654b23b63b67653ca39a39a3443ca3b639c62f4b239a39c7673ca4503ca7677674304307677674504327673ca4303ca7664b23c83c87663ca3a43a432f3ca3c83a562f4b23a43a532f3ca4f13ca62f4b23a63a632f4b24f14b262f3ca3a63a63343ca4b03ca62f4b257b4b23444b24b04b262f3ca57b3ca⟩,
⟨107,7,[w 624,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a4d17e139a4304d14d443042139a39f39f3a44d94d93a439a3a43a44283a44304353a44a04af4af39a57a39a4af4305404304af3a44b43a43ca4b14b13ca3b439a3ca39a3ca4304323ca3c83a43a53a53ca4b14b13ca3a64de4de3a639a3a63a64223a64304313a63a43a63a63c93a64af4b03a63a63ca4b23a64e94d14e94d13b639a5364305364304ed3a44ed3a44af4ff4af57a4b13ca4b13ca4f13a64f13a6⟩,
⟨107,7,[w 27,w 6,w 1,w 22,w 252,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a43b639a3b639a4504304504303c83a43c83a44af39a59939a4af4305404304af3a44b43a44ff4af3b639a3b639a4504304504303c83a43c83a43ca3ca4af4b150139a3a63a63b73a64304313a63a43a63a63c93a64f14f13a63a64af4b03a63a64b14b23a640e39a4d14304d44304d93a44d93a44d14e94e94d14af4a04af4d14b14e94b14d14de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 22,w 252,w 2,w 0,w 3,w 5],hints 0x39a2dd39a5764d14d157660e40e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a476b43043076b48c4353a44303a43844e94e96eb4d14d174e4e94e93844d14d16053b63b62dc39a39a6003b63b660539a39a60745045076b43043076b4504506074304306063c83c838b3a43a438b3c83c86063a43a462e62e4a04af4d14af4af5764af59939a39a5995764b64af39a39a4af5404af76b43043076b5405404af4304304af4fd4af5163a43a45164fd4b44af3a43a438a7ac4ff4af6074af6004e94e94b14d14b14b14e94b138a4d14d14b13b63b677739a39a6003b63b64b139a39a4b145045076b43043076b4504504b14304304b13c83c876e3a43a46003c83c84b13a43a46008013ca4b16073ca6004af4af4b138a4b138a38a5013a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a676b43043076b43d4313a64303a62b03a43a43a63c83a63a63a43a662e3c83c93a662e3a64f13844f14f162e4f13a63843a63a64c23a662e4af4af3444c24b03a64af3a63a64c43a64f14b14b14f14c44b23a64b13a6⟩,
⟨107,6,[w 27,w 6,w 1,w 22,w 2,w 0,w 297],hints 0x42139a39f39f39a3a43a44283a44304353a44af39a57a39a4af4305404304af3a44b43a43b639a39c39c3ca4304323ca3c83a43a53a53ca4ae4af3ca39a3a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4df3a64d139a40e39a4d14304d44304d93a44d93a44af4a04af4d14d13ca4d23ca4de3a64de3a6⟩,
⟨107,7,[w 6,w 1,w 22,w 2,w 0,w 3,w 297,w 5],hints 0x7014d17634d12df4d15764d139a39a4304d14d44305274304305275274304305273a44d94d93a44d93a43a44d94d93a43a44d93a44304353a44a04af4af4ff57a4af4af57a57a4af4af4305404304af3a44b43a43ca4d14d23ca8273ca3ca4b15963ca3ca5763ca4304323ca3c83a43a53a53ca4ae4af3ca3a64de4de3a64de3a63a64de4de3a63a64de3a64304313a63a43a63a63c93a64af4b03a63a63ca4df3a6⟩
]
def nb23 : Array Node := #[
⟨107,7,[w 27,w 90,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a44af39a59939a4af4305404304af3a44b43a43b639a39c39c3ca4304323ca3c83a43a53a54ae4af3ca39a3a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4df3a66e139a2df39a5404305404304fd3a44fd3a44ff4af4b13ca6ad3a637b3a640e39a4d14304d44304d93a44d93a44af4a04af4d14d13ca4d23ca4de3a64de3a64d17016e14d1⟩,
⟨107,8,[w 90,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a2e139a5764d14d157667840e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a480143043080148c4353a44303a469b69b4a04af4d14af4af5764af59939a39a5995764b64af39a39a4af5404af8014304308015405404af4304304af4fd4af5163a43a45164fd4b44af3a43a43ca4e93ca5b84d14d15b84e94d23ca4d13ca8083b63b63ca39a39a3ca3b639c38a39a39c3ca4503ca8014304308014504323ca4303ca8043c83c83ca3a43a43ca3c83a538a3a43a538a38a4ae6004af4af3ca38a3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a680143043080143d4313a64303a63343a43a43a63c83a63a63a43a669b3c83c93a64c23a669b4af4af3344c24b03a64af3a63a669b3a64f13ca3ca4f169b4df3a63ca3a65e638a5e66074d14d160557657660039a39a2e057657660539a39a6075405408014304308015405406074304306064fd4fd6003a43a43344fd4fd6063a43a470938a4ff6074af4af76b6004b16073ca3ca38469b38469b3a63a669b60037b3843a63a6⟩,
⟨107,6,[w 27,w 6,w 1,w 22,w 2,w 0,w 393],hints 0x42139a39f39f39a3a43a44283a44304353a44af39a57a39a4ff4305404304fc3a44ff3a43b639a39c39c3ca4304323ca3c83a43a53a53ca4b14b13ca39a3a63a63b73a64304313a63a43a63a63c93a64ff57b3a63a63ca4b23a64d139a40e39a4d14304d44304d93a44d93a44ac4ac4ff4d14b13ca4b13ca4de3a64de3a6⟩,
⟨107,7,[w 6,w 1,w 22,w 2,w 0,w 3,w 393,w 5],hints 0x7044d17634d12e34d15764d139a39a4304d14d44305274304305275274304305273a44d94d93a44d93a43a44d94d93a43a44d93a44304353a44f34d14af4af57a4ff4ff57a4b64ff4ff4305404304fc3a44ff3a43ca4b14b13ca6003ca3ca6054b13ca3ca4b13ca4304323ca3c83a43a53a53ca4b14b13ca3a64de4de3a64de3a63a64de4de3a63a64de3a64304313a63a43a63a63c93a64ff57b3a63a63ca4b23a6⟩,
⟨107,7,[w 27,w 180,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a44ff39a5c239a4ff4305404304fc4ff3a43b639a39c39c3ca4304323ca3c83a43a53a53ca4b14b13ca39a3a63a63b73a64304313a63a43a63a63c93a64ff2d43a63a63ca4b23a65f439a2e339a5404305404304fd3a44af4af4b13ca4b13ca6ad3a66ae3a640e39a4d14304d44304d93a44d93a44d14f34ff4d14b13ca4b13ca4de3a64de3a64d170479c4d1⟩,
⟨107,8,[w 180,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a2e539a5764d14d157638b40e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a480543043080548c4353a44303a46a06a04f34ff4d14d14ff5764ff5c239a39a5c25765764ff39a39a4ff5404ff8054304308055405404ff4304306a16a14fc4ff38b4ff6a13a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca8054304308054504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca5163ca4b14ff4b14b15164b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a680543043080543d4313a64303a63343a43a43a63c83a63a63a43a66a03c83c93a66a03a66a04ff4ff3346a02d53a64ff3a63a64c43a64f13ca3ca4f14c44b23a63ca3a65eb32c5eb6074d14d133957657660039a39a2e45765765f439a39a60754054080543043080554054060743043077038b4fd6073a43a470a6a14af6074ff4af6064b14b16003ca3ca6004b14b16063ca3ca3846a03846a03a63a66a03343853843a63a6⟩,
⟨107,7,[w 27,w 431,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x42139a39f39f39a42139a42148c43048c4304af39a57a39a4af43052a4304fc4fd4af3b639a39c39c3ca4304323ca4b13ca3ca4b13ca4b14b13ca39a3a63a63b73a64304313a650a3a63a64fe3a64af4b03a63a63ca4b23a639a42139a42148c43048c4303a43a44ff4af3ca4b13ca4b13a62ae3a66ad40e39a4d14304d44304fd4d14d15204af4a04af4d14b13ca4b13ca4de3a64de3a65204d14d1520⟩,
⟨107,8,[w 431,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a2e739a5764d14d157638b40e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f6a14d14d14fd5204fd4fd4d14d138b5205204fd39a39a32c42142133439a39a4fd4214214fd48c48c7ae4304307ae48c48c4fd4304306636634a04af4d14af4af5764af57a39a39a57a5764b64af39a39a4af5404af7ae4304307ae54052a4af4304306a16a14fc6314fd4fd4af6a14af3ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca7ae4304307ae4504323ca4303ca4b17ad4b13ca4fd3ca3ca32c3ca4b14fd4b13ca4af3ca4b157a4b14b14af4b13ca57a3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a67ae4304307ae43d4313a64303a632c50a50a3a64fd3a63a650a3a66634fd4fe3a64c23a66634af4af32f4c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a63844d14d16ec52052075b4d14d138452052033439a39a32c42142133439a39a32c42142160748c48c7ae4304307ae48c48c60743043070a6a13a46074fd3a47706314ff6074af4af38a3ca3ca6064b14b16063ca3ca38a4b14b13843a63a666332c2af6633a63a6384663384⟩,
⟨107,7,[w 6,w 1,w 22,w 948,w 0,w 3,w 5],hints 0x39a5f439a5b34d14d15b363740e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a481943043081948c4353a44303a474d74d4a04af4d14af4af5f44af57e39a39a57e3334b64af39a39a4af5404af81943043081954052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca8194304308194504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a681943043081943d4313a64303a63343a43a43a63c83a63a63a43a674b3c83c93a64c23a674b4af4af3344c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,7,[w 6,w 1,w 22,w 2,w 500,w 3,w 5],hints 0x39a5f439a5b34d14d15b35f440e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a45f44304305f448c4353a44303a47557554a04af4d14af4af5f44af5f439a39a6aa3334b64af39a39a4af5404af5f443043070c54052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca5f44304305f44504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a67544304305f443d4313a64303a63343a43a43a63c83a63a63a43a67543c83c93a64c23a67544af4af3344c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 6,w 1,w 685,w 22,w 2,w 0,w 3,w 5],hints 0x39a5f439a5b34d14d15b35f440e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a470c43043070c48c4353a44303a45f75f74a04af4d14af4af5f44af5f439a39a6aa3334b64af5404af70c43043070c54052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a46ad5f46ad6074d14d17b35f457660739a39a60770c60770c43043070c5f42ea6074304306a15f46a15f43a43a43345f42e96a13a43a48095f457a6074af4af3ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca70c43043070c4504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3ca6053ca5f438a38a5f46056053ca38a3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a670c43043070c43d4313a64303a63343a43a43a63c83a63a63a43a65f73c83c93a64c23a65f74af4af3344c24b03a64af3a63a65f73a65f73843845f45f737b3a63843a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,6,[w 27,w 263,w 6,w 22,w 2,w 0,w 3],hints 0x4443b63c03c03b63a43a444c3a44304353a44af3b657a3b64af4305404304af3a44b33a43d63a63a63b73a64304313a63a43a63a63c93a64af4b03a639c39c3ca3b63ca4324303ca3a53a53a43c83ca4b14b13ca3a64b23a63ca40d3b64d24304d54304da3a44da3a44af4a04af4d24de3a64de3a64b13ca4b13ca⟩,
⟨107,7,[w 263,w 6,w 22,w 2,w 0,w 3,w 5],hints 0x3b62ec3b65764d24d25767e740d3b64d23b64305224305294d24d25295224d54304d24305294444444303b63b64304443c05293b63c03a44d23a44da5224da4da4d24da3a45223a44da3b63b63a44443a43a43b63a44da44444c3a448c3a482743043082748c4353a44303a47e87e84a04af4d24af4af5764af57a3b63b657a5764b64af3b63b64af5404af8274304308275405404af4304304af4fd4af5163a43a45164fd4b34af3a43a43a64d23a64de5224de4de4d24de3a65223a64de3d63d63a63b63a63a63d63a64de3b63b73a643d3a682743043082743d4313a64303a62b13a43a43a63c83a63a63a43a67e73c83c93a64c23a67e74af4af3384c24b03a64af3a63ca63d3ca4b14d24b14b18084b13ca4d23ca4b157639c3ca3b639c3ca5763ca4b13b63b63ca4303ca8274504328274304303ca4503ca4b13a43a53ca3c83a53ca3a43a44b13c83c83ca57a3ca4b14af4b14b157a4b13ca4af3ca3ca3a63a64c44de4b24c43a63a63ca4de3ca⟩,
⟨107,7,[w 27,w 6,w 1,w 22,w 2,w 0,w 130],hints 0x52742142143039a39a43042139f52739a39f4d939a39a3a44213a43a439a3a44d94214283a448c3a481a43043081a48c4353a44303a46aa8214af57a39a39a57a54054081a43043081a54054057a43043057a4fd4fd5c23a43a45c24fd4fd57a3a43a43333b63b63ca39a39a3ca3b639c33339a39c3ca4503ca81a43043081a4504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca5993ca4b157a4b14b15994b13ca57a3ca4de39a39a3a63b63a63a639a3a64de3b63b73a643d3a681a43043081a43d4313a64303a62b23a43a43a63c83a63a63a43a67413c83c93a65883a674157a57a2d658857b3a657a3a63a64c43a64f13ca3ca4f14c44b23a63ca3a64d16f24d157639a39a57681640e4d139a39a4d15274d15204304305205274d44d14304305204d94d94d13a43a44d14d94d95203a43a44d16aa4ac57657a4ac5767415764d157a4d14d14b14b14e93ca3ca4e94b14b14d13ca3ca5204de4de4d13a63a64d14de4de5203a63a6⟩,
⟨107,7,[w 27,w 6,w 1,w 22,w 2,w 0,w 3,w 130],hints 0x39a39a5274304305275274304305274d93a43a44d94d93a43a44d93a44304353a44af4af6aa57a6aa5404305404304fd3a44fd3a42ec3ca3ca6e14b13ca3ca4b13ca4304323ca3c83a43a53a53ca4b14b13ca4de3a63a64de4de3a63a64de3a64304313a63a43a63a63c93a657a57b3a63a63ca4b23a68237634d15764d14d14304d44304d93a44d93a44d157a63a4d14b13ca4b13ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 22,w 2,w 0,w 3,w 130,w 5],hints 0x38463a3846ed4d14d176363a7633844d14d16212ef2ee5764d14d157663a5766214d14d160080939a57660739a4305204305274d14d15275204d44304d14305277785274306074304307784305276075275277785274305764304307784305275765273a44d13a44d95204d94d94d14d93a45203a44d938b4d93a432c3a43a438b3a44d932c4d94d93344d93a45763a43a43343a44d95764d93a448c3a477843043077848c4353a44303a463a63a56e57a4d14d13397b34af57a6074af33957657657a60057a6aa3334b657a54054077843043077854054057a43043057a4fd4fd5c23a43a45c24fd4fd57a3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca3506002ed3ca6053ca3ca6003ca3506056054b17774b13ca5763ca3ca6003ca4b15764b13ca4503ca7784304307784504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca5993ca4b157a4b14b15994b13ca57a3ca3a64d13a64de5204de4de4d14de3a65203a64de63a4de3a63843a63a663a3a64de3844de4de5854de3a65763a63a65853a64de5764de3a643d3a677843043077843d4313a64303a62b33a43a43a63c83a63a63a43a663a3c83c93a65883a663a57a57a2d758857b3a657a3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 533,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a6ad39a5b34d14d15b35f440e39a4d139a4305204305274d14d15275204d44304d143052742142143039a39a43042139f52739a39f3a44d13a44d95204d94d94d14d93a45203a44d939a39a3a44213a43a439a3a44d94214283a448c3a480943043080948c4353a44303a46ad6ad56e57a4d14d167133457457a60057a5f439a39a57a54054080943043080954054057a43043057a4fd4fd5c23a43a45c24fd4fd57a3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca8094304308094504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca5993ca4b157a4b14b15994b13ca57a3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a680943043080943d4313a64303a63343a43a43a63c83a63a63a43a66ad3c83c93a65883a66ad57a57a33458857b3a657a3a63a64c43a64f13ca3ca4f14c44b23a63ca3a65f76005f76074d14d177860057660739a39a6075405408094304308095405406074304306a14fd4fd6003a43a43344fd4fd6a13a43a470c5f44af60757a4af6054b14b16003ca3ca6004b14b16053ca3ca3846ad3846ad3a63a66ad60037b3843a63a6⟩,
⟨107,7,[w 27,w 155,w 6,w 1,w 22,w 2,w 0],hints 0x3a448c3a482143043082148c4353a44303a44af5404af5cc4304305cc54052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a43ca4503ca8214304308214504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a643d3a682143043082143d4313a64303a62b43a43a43a63c83a63a63a43a678d3c83c93a64c23a678d4af4af2d84c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a639a43039a42152742142143039f39a52739f4213a43a439a4d939a39a3a43a44214d942881a6aa57a39a4af39a39a3ca39a3b64b13b63b63ca39c39a4b139c3b63a63a639a4de39a39a3a63a63b64de3b74d15274d15204304305205274d44d14304305204d94d94d13a43a44d14d94d95203a43a44d14af4af57656c4a05764af4af4d156c4d14d14b14b14e93ca3ca4e94b14b14d13ca3ca5204de4de4d13a63a64d14de4de5203a63a65f45f440e4d139a39a⟩,
⟨107,8,[w 155,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x68b3392f25764d14d15765f45765f44d14d14305204305274d14d15275204d44304d14305277b35274305764304307b34305275765273a44d13a44d95204d94d94d14d93a45203a44d93344d93a45763a43a43343a44d95764d93a448c3a47b34304307b348c4353a44303a466b66b4a04af4d14af6713345743395765764af5f44af4af5404af7b34304307b354052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b17b24b13ca5763ca3ca3443ca4b15764b13ca4503ca7b34304307b34504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de5854de3a65763a63a65853a64de5764de3a643d3a67b34304307b343d4313a64303a62b53a43a43a63c83a63a63a43a666b3c83c93a64c23a666b4af4af2d94c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a638466b3846ed4d14d17635f47633844d14d170c5f439a60757639a6074304307b35275277b343043060752752732c3a43a438b4d94d938b3a43a432c4d94d977833957a6074af4af38a3ca3ca6054b14b16053ca3ca38a4b14b13843a63a666b4de4de66b3a63a63844de4de⟩,
⟨107,7,[w 6,w 1,w 22,w 2,w 544,w 0,w 3,w 5],hints 0x4214d15764214304d14d44304214304305273844d181b4d139a39a57642148c43048c4304d14d94d95254d942142842848c43048c4303a43a44fd4d95be4d15764215764215404305404304af4af4fd4d94fd4d93ca4b14b13ca4443ca3ca4233ca4304323ca8083ca3ca38a4b13ca3ca4b13ca4b14b13ca3a64de4de3a643a3a63a64223a64304313a64de3a63a64de4d93a63a64fe3a65c232f3a63a63ca4b23a6⟩,
⟨107,7,[w 274,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x52742142143039a39a43042139f52739a39f4d939a39a3a44213a43a439a3a44d94214283a448c3a482243043082248c4353a44303a44af5764af57a39a39a57a5764b64af39a39a4af5404af82243043082254052a4af4304304af4fd4af4ff3a43a44ff4fd4dc4af3a43a44b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca8224304308224504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca4de39a39a3a63b63a63a639a3a64de3b63b73a643d3a682243043082243d4313a64303a632c3a43a43a63c83a63a63a43a679c3c83c93a64c23a679c4af4af32f4c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a64d15764d16f239a39a76357640e4d139a39a4d15274d15204304305205274d44d14304305204d94d94d13a43a44d14d94d95203a43a44d14af4af3845c24a03844af4af4d15c24d14d14b14b14e93ca3ca4e94b14b14d13ca3ca5204de4de4d13a63a64d14de4de5203a63a6⟩,
⟨107,8,[w 6,w 1,w 22,w 177,w 2,w 0,w 3,w 5],hints 0x4213394215764d14d15765e15764214d14214305204305274d14d15275204d44304d14305274214214305764304304214305275765275e14d14d14d95204d94d94d14d95e15205254d932c4d932c42142133932c4284d948c48c6d74304306d748c48c4d94304305e132c2f538b4d14d138b5e138b5f44d14d16f132c39a60742139a60748c48c6e44304306d748c48c6074304306ea32c3a46074d93a46db5dc4a04af4d14af4af5764af57a42142157a5764b64af4214214af5404af6d74304306e454052a4af4304304af4fd4af4ff4d94d94ff4fd4dc4af4d94af4af32c4af5c26a15c25c22f45c24af6a14af3ca4e93ca4b14d14b14b14e94b13ca4d13ca4b14444443ca4213ca3ca4443ca4b14214233ca4503ca6d74304306d74504323ca4303ca4b14ed4b13ca4d93ca3ca4ed3ca4b14d94b14b16054b13ca38a3ca3ca6053ca4b138a4b13ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de43a43a3a64213a63a643a3a64de4214223a643d3a66d74304306d743d4313a64303a632c4d94d93a64fd3a63a64d93a65dc4fd4fe4de5dc4de3a63843a63a65dc3a64de3844de3a64c23a65dc4af4af32f4c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,7,[w 27,w 6,w 1,w 22,w 2,w 0,w 3,w 89],hints 0x42139a52743043052748939a39f39f4d93a439a3a44283a44304353a44af4ff4ff4af4af39a57a39a4af43052a4304af3a44ff3a44b13ca3ca4b13b639a39c39c3ca4304323ca3c83a43a53a53ca4b14b13ca6ae3a63a66ad39a3a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4b23a65204d14d152040e39a4d14304d44305203a44d13a44af4a04af4d14b13ca4b13ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 22,w 2,w 0,w 3,w 89,w 5],hints 0x6294d14d138b52052038b4d14d162952052039a2f739a5b34d14d15b362940e39a4d139a32c6ea42139a60739a4305204305274d14d15275204d44304d14305276e752743060743043073f43052760752752748948943039a39a43048939f52739a39f3a44d13a45ab5205205ab4d14d13a45203a43346f14d93a46073a433439a39a3a432c3a433932c4283a448c3a473f43043073f48c4353a44303a47436244a04af4d14af4af38b4af4ff6004ff4ff38b4ff4af3344af4af3344af57a39a39a57a33457a4af39a39a4af5404af73f43043073f54052a4af4304304af3344af4ff3a43a44ff6374ff4af3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b16004b13ca6053ca3ca6003ca4b16054b14b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca73f43043073f4504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a63346243853a63843a63a66243a66243843844de39a39a3a63b63a63a639a3a64de3b63b73a643d3a673f43043073f43d4313a64303a63343a43a43a63c83a63a63a43a66243c83c93a64c23a66244af4af3344c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,7,[w 6,w 1,w 22,w 557,w 2,w 0,w 3,w 5],hints 0x4214d15764214304d14d44304214304305273a44fd4d13a43953a43a44213a44304353a44d15204d152057642139a39a5404305404304d93a44fd3a44f34d14ff4215764214ff4305404304fd3a44dc3a44af4af3ca4b14b13ca4443ca3ca4233ca4304323ca3c83a43a53a53ca4b14b13ca3ca4b14b13ca3a64de4de3a643a3a63a64223a64304313a63a43a63a63c93a64de4de3a63a64ff32f3a63a63ca4b23a6⟩,
⟨107,7,[w 166,w 27,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x4214304305273953a44213a44304353a44af42157a4214af43052a4304af3a44ff3a44443ca3ca4233ca4304323ca3c83a43a53a53ca4b14b13ca43a3a63a64223a64304313a63a43a63a63c93a64af4b03a63a63ca4b23a65764214d14304d44305203a44d13a44af4a04af4d14b13ca4b13ca4de3a64de3a639a39a5554305554304d93a44ff4af4ff4af6e13ca6e23ca4de3a64de3a64d15204d1520⟩,
⟨107,8,[w 166,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x4212fa4215764d14d157665e5764214d14214305204305274d14d15275204d44304d14305274214214305764304304214305275765273a44d13a45ab5205205ab4d14d13a45203a433632c3953a432c3a432c4214213a448c3a46ea4304306ea48c4353a44303a47f16564a04af4d14af4af5764af57a42142157a5764b64af4214214af5404af6ea4304306ea54052a4af4304304af32c4af4ff3a43a44ff6684ff4af3a43a43ca4e93ca4b14d14b14b14e94b13ca4d13ca4b14444443ca4213ca3ca4443ca4b14214233ca4503ca6ea4304306ea4504323ca4303ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de43a43a3a64213a63a643a3a64de4214223a643d3a66ea4304306ea43d4313a64303a632c3a43a43a63c83a63a63a43a66563c83c93a64c23a66564af4af32f4c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a665e4d14d138b52052038b4d14d165e52052073f32c39a60742139a6075555556ea43043078c5555556074304306d732c4d96073a43a46a14ff4ff32c4af4af2f94ff4ff6a14af4af60532c6056063ca3ca60632c6066053ca3ca3844de4de6563a63a66564de4de3843a63a6⟩,
⟨107,7,[w 6,w 1,w 22,w 2,w 257,w 0,w 3],hints 0x52742142143039a39a43042139f52739a39f4d15b34d16f239a39a7635b340e4d139a39a4d15274d15204304305205274d44d14304304d939a39a3a44213a43a439a3a44d94214283a448c3a482443043082448c4353a44303a43a44d13a44d95204d94d94d14d93a45203a44af5f44af57a39a39a57a33357a4af39a39a4af5404af82443043082454052a4af43043057a3844a04af4d14af4af3844af57a4d14d14af4fd4af4ff3a43a44ff4fd4dc4af3a43a44b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca8244304308244504323ca4303ca3ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13c83c83ca3a43a43ca3c83a54b13a43a53ca4af3ca4b14ff4b14b14af4b13ca4ff3ca4de39a39a3a63b63a63a639a3a64de3b63b73a643d3a682443043082443d4313a64303a63a64d13a64de5204de4de4d14de3a65203a63343a43a43a63c83a63a63a43a67a73c83c93a64c23a67a74af4af3344c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 148,w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x39a33939a5b34d14d15b369640e39a4d139a4305204305274d14d15275204d44304d143052748948943039a39a43048939f52739a39f6964d14d14d95204d94d94d14d969652052533632c39533439a39a4d932c4d94d948c48c6f14304306f148c48c4d94304307f268e4a04af4d14af4af3344af57a39a39a57a33457a4af39a39a4af5404af7df4304306f154052a4af4304304af4fd4af4ff4d94d94ff4fd4dc4af4d94af3ca4e93ca4b14d14b14b14e94b13ca4d13ca4b13b63b63ca39a39a3ca3b639c4b139a39c3ca4503ca6f14304306f14504323ca4303ca4b14ed4b13ca4d93ca3ca4ed3ca4b14d94b13ca4af3ca4b14ff4b14b14af4b13ca4ff3ca3a64d13a64de5204de4de4d14de3a65203a64de39a39a3a63b63a63a639a3a64de3b63b73a643d3a66f14304306f143d4313a64303a63344d94d93a64fd3a63a64d93a668e4fd4fe3a64c23a668e4af4af3344c24b03a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a66963342fc38b4d14d138b69638b5f44d14d16d732c42160739a39a6074304306f148c48c7df43043060748c48c73f3343a46074d93a433457a57a38b4af4af38b57a57a5f44af4af6063346066053ca3ca6053346056063ca3ca38468e38468e3a63a668e3343853843a63a6⟩,
⟨107,7,[w 47,w 27,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a44af39a57a39a4af43052a4304af3a44dc3a43b639a39c39c3ca4304323ca3c83a43a53a53ca4ff4af3ca39a3a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4f13a640e39a4e94304eb4304d93a44d93a44af4a04af4e94e84e93ca4de3a64de3a664e39a5274305274304d93a44d93a44ff4af4ff4af4b13ca4de3a64de3a64d14d1⟩,
⟨107,7,[w 302,w 27,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a44af39a57a39a4af43052a4304af3a44ff3a43b639a39c39c3ca4304323ca3c83a43a53a53ca4b14b13ca39a3a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4b23a657639a5274305274305203a45254af4a04af5204b13ca4b13ca4de3a64de3a662939a5554305554304d93a44ff4af4ff4af6e13ca6e23ca4de3a64de3a64d14d1⟩,
⟨107,7,[w 223,w 27,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x42139a39f39f39a3a43a44283a44304353a44af39a57a39a4af43052a4304af3a44ff3a43b639a39c39c3ca4304323ca3c83a43a53a53ca4b14b13ca39a3a63a63b73a64304313a63a43a63a63c93a64af4b03a63a63ca4b23a640e39a4d14304d44304cc4d13a44af4f34af4d14b13ca4b13ca4de3a64de3a665e39a5274305274304d93a44af4ff4af4ff4b13ca4b13ca6ad3a66ae3a65204d1⟩
]
def nb24 : Array Node := #[
⟨107,8,[w 27,w 6,w 1,w 22,w 2,w 0,w 3],hints 0x6f25274214216f243039a39a6f243042139f6f252739a39f3394d939a39a2fa3a44213a42f73a439a3a43394d94214286f23a448c3a46f26f24304306f26f248c4356f23a44303a43394af2f24af6ad57a39a39a2ef57a2ee57a5f44af39a39a6f24af5404af6f26f24304306f26f254052a6f24af4304302e74af4fd4af2e54ff3a43a438b4ff4fd4dc7de4af3a43a46e14b13b63b66e13ca39a39a2c73ca3b639c6b34b139a39c6f23ca4503ca6f26f24304306f26f24504326f23ca4303ca6e24b13c83c86e23ca3a43a42c23ca3c83a56b34b13a43a52e13ca4af3ca6b34b14ff4b12dd4b14af4b16b33ca4ff3ca6ad4de39a39a6ad3a63b63a66ad3a639a3a66ad4de3b63b76f23a643d3a66f26f24304306f26f243d4316f23a64303a66ad2b63a43a46ad3a63c83a66ad3a63a43a66ad6ad3c83c96ad3a64c23a66ad6ad4af4af6ad2da4c24b06ad3a64af3a66ad3a64c43a66ad4f13ca3ca6ad4f14c44b26ad3a63ca3a638b76338b40e6f24d139a39a6f24d15274d16f25204304306f25205274d46f24d14304303395204d94d93004d13a43a43394d14d94d92ff5203a43a45f44d14af4af6ad38457a4a06ad3844af4af6ad4d157a4d16b34d14b14b12fe4e93ca3ca3394e94b14b16e14d13ca3ca6ad5204de4de6ad4d13a63a66ad4d14de4de6ad5203a63a6⟩,
⟨107,9,[w 6,w 1,w 22,w 2,w 0,w 3,w 5],hints 0x37639a30139a38b5764d14d138b57637640e37639a4d139a6074305204306075274d14d16075275204d46074304d143060752742142160743039a39a60743042139f60752739a39f3763a44d13a438b4d95204d938b4d94d14d93763a45203a42fd4d939a39a2fb3a44213a42f83a439a3a42f64d94214286073a448c3a460760743043060760748c4356073a44303a43846ba3844a06074af4d14af2f34af5764af2f157a39a39a2f057a5764b62eb4af39a39a6074af5404af60760743043060760754052a6074af4304302e84af4fd4af2e64ff3a43a438b4ff4fd4dc6a14af3a43a43763ca4e93ca38a4b14d14b138b4b14e94b138a3ca4d13ca6054b13b63b66053ca39a39a2c83ca3b639c38a4b139a39c6073ca4503ca6076074304306076074504326073ca4303ca6064b13c83c86063ca3a43a42c33ca3c83a538a4b13a43a52e23ca4af3ca38a4b14ff4b12de4b14af4b138a3ca4ff3ca3843a64d13a63844de5204de3844de4d14de3843a65203a63844de39a39a3843a63b63a63843a639a3a63844de3b63b76073a643d3a660760743043060760743d4316073a64303a63842b73a43a43843a63c83a63843a63a43a63843843c83c93843a64c23a63843844af4af3842db4c24b03843a64af3a63843a64c43a63844f13ca3ca3844f14c44b23843a63ca3a6⟩,
⟨107,8,[w 274,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3975be39757638d5765765be57639738d39742c7ba42c5275be5275277ba52742c5be42c52741e41e42c39739742c41e39d52739739d3a15be3a14d95e14d94d95be4d93a137a3a14d93973973a141e3a13a13973a14d941e4243a148b3a17ba42c42c7ba48b4343a142c3a179c5be5be4af79c4af4af5be4af5e179c2f54af3e83e857a39739757a3e839a4af39739a4af45f45f7ba42c42c7ba45f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca32c3ca4b15be4b14b15e14b13ca5be3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca7ba42c42c7ba44e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a679c3a64de5be4de4de79c4de3a65be3a64de3973973a63b23a63a63973a64de3b23b33a643c3a67ba42c42c7ba43c42d3a642c3a632c3a13a13a63c43a63a63a13a679c3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a670f38d4a03915be4a07b95765766be3973976435765767183973973915275277ba42c42c7ba52752739142c42c7b14d94d96bd3a13a16424d94d97153a13a179c4af4af3845c25c23844af4af79c5c25c238a4b14b16bf3ca3ca6444b14b138a3ca3ca3844de4de79c3a63a679c4de4de3843a63a6⟩,
⟨107,8,[w 6,w 1,w 7,w 177,w 0,w 3,w 89,w 5],hints 0x3394ce4ce4d94a04a04d94ce4a43394a04a442456e4244e14a04a04e156e4d64244a042432c6d941e4244d942442c51e42c5274a04a052751e4a742c4a042c5276d852742c4d942c42c73e42c5274d94d952742442442c4e142c42c42442c5274e15273a15be3a15ab4a04a05ab5be3ad3a14a03a133632c3363a14d93a174237c3973a14243a13a148b3a173e42c42c73e48b4343a142c3a17254a04a04af4ce4af4af4a04af3394ce4d14af4fd4af4ff4d94d94ff4fd4dc4af4d94af4af45d45d57a42442457a45d4284af4244284af45f45f73e42c42c73e45f4304af42c4304af3ea3ea5c23a13a15c23ea3a44af3a13a43ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b14ed4b13ca4d93ca3ca4ed3ca4b14d94b14b14484483ca4243ca3ca4483ca4b14244263ca44e3ca73e42c42c73e44e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a632f4d94d93a64fd3a63a64d93a67254fd4fe4de43b43b3a64243a63a643b3a64de4244253a643c3a673e42c42c73e43c42d3a642c3a64de3a13a13a63c43a63a63a13a64de3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 131,w 6,w 1,w 7,w 177,w 0,w 3,w 5],hints 0x4245be4245764ce4ce5765be4d64244ce42442c55042c5274ce4ce5275504d342c4ce42c52742442442c57642c42c42442c5275765273a15be3a138b4ce4ce38b5be5be3a14ce3a17fd37c3973a14243a13a148b3a17f542c42c6dc48b4343a142c3a16c74f34f34af4ce4af4af4f34af5e14ce4d14af45d45d57a42442457a45d4284af4244284af45f45f6dc42c42c6dc45f4304af42c4304af3ea3ea5c23a13a15c23ea3a44af3a13a43ca4e63ca4b14ce4b14b14e64b13ca4ce3ca4b14484483ca4243ca3ca4483ca4b14244263ca44e3ca6dc42c42c6dc44e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a64de43b43b3a64243a63a643b3a64de4244253a643c3a66dc42c42c6dc43c42d3a642c3a64de3a13a13a63c43a63a63a13a64de3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a66f332c4a44d94ce4a44d95764d93394244243365765764d94244244d95274d96dc42c42c7f55275274d942c42c32c65e5ab4d93a13a14d94af4af4fd4ff4dc4fd4af4af4d94ff4d94d94b14b14ed3ca3ca4ed4b14b14d93ca3ca4fd6c74fe4d93a63a64d932f4d94fd3a63a6⟩,
⟨107,9,[w 6,w 1,w 7,w 177,w 2,w 0,w 3,w 5],hints 0x33941e56e41e5e15764a04a05e157656e4ac33941e4a041e60342c51e42c6035274a04a060352751e4a760342c4a042c60352741e41e60342c57642c60342c41e42c60352757652732c3054ce4ce5e14d94a04a05e14d94ce4a432c32c4a04a432c4d932c4d932c32c41e41e32c30432c4246034d948b48b60360342c42c60360348b48b6034d942c42c32c3035be5be5e138b4a04a05e138b5be5be32c38d4a04a032c6b832c39760339141e39760339148b48b60360342c42c60360348b48b60339142c42c32c67232c3a16033914d93a15dc5dc4a04a05dc4af4ce4af5dc4af4a04af5dc2f64ce4d15dc4af4584585dc57a41e41e5dc57a4584215dc4af41e4216034af45f45f60360342c42c60360345f4306034af42c4305dc4af4fd4af5dc4ff4d94d95dc4ff4fd4dc5dc4af4d94af5dc4af3844af5dc5c25dc5c25dc5c23845c25dc4af5dc4af32c3ca4a03ca5df4b14ce4b15e14b14a04b15df3ca4ce3ca5f54b14404405f53ca41e3ca32c3ca4403ca5df4b141e4206033ca44e3ca60360342c42c60360344e42e6033ca42c3ca5f64b14ed4b15f63ca4d93ca32c3ca4ed3ca5df4b14d94b15f54b13924b15df3ca38a3ca32c3ca3923ca5df4b138a4b15dc3ca4af3ca5dc40a4ff40a5dc40a4af3cc5dc3ca4ff3ca5dc3a64b83a65dc4de4a04a05dc4de4b84a15dc3a64a03a65dc4de4394395dc3a641e3a65dc3a64393a65dc4de41e41f6033a643c3a660360342c42c60360343c42d6033a642c3a65dc32c4d94d95dc3a64fd3a65dc3a64d93a65dc5dc4fd4fe5dc4de5dc4de5dc3a63843a65dc3a65dc3a65dc4de3844de5dc3a64c23a65dc3ef4af3ef5dc3ef4c23a75dc3a64af3a65dc3a64c43a65dc4f13ca3ca5dc4f14c44b25dc3a63ca3a6⟩,
⟨107,7,[w 411,w 1,w 7,w 2,w 0,w 3,w 160,w 5],hints 0x4ce4a13974a14ad3973975855b339742c4a14a842c42c55555542c43939739d39d3a14a14a53a13a14d95ab3a13973a13a14243a142c4343a14a14b04b05214b04ff4ff4b03e839739a39a45f42c4304303ea3a13a43a43ca4b24b23ca3ca5b85b83ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64a14de3a63a64de4de3a63b33a63a63973a642d42c3a63c53a63a63a13a63a73ef3a63a64b23ca3a6⟩,
⟨107,8,[w 411,w 1,w 7,w 2,w 0,w 3,w 89,w 5],hints 0x37c4ce4ce6294a14a16294ce4ce3074a14a139756e3975b34a14a15b356e3d03974a139737c6574393977ff39742c51f42c5284a14a152851f4a842c4a142c52880052842c62942c42c80042c52862952852848748742c39739742c48739d52839739d3a14ce3a15ab4a14a15ab4ce4ce3a14a13a137c68f4d93a17ff3a137c3973973a137c3a132f37c4243a148b3a180042c42c80048b4343a142c3a16244a14a14b04ce4b04b04a14b03344ce4d14b06244b04ff6244ff4ff6244ff4b06244b04b03e83e857a39739757a3e839a4b039739a4b045f45f80042c42c80045f4304b042c4304b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4a13ca4b24ce4b24b24a14b23ca4ce3ca4b232f4b23ca7ff3ca3ca37c3ca4b27e64b24b23b23b23ca3973973ca3b23984b23973983ca44e3ca80042c42c80044e42e3ca42c3ca4b23c43c43ca3a13a13ca3c43a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64f33a64de4a14a14de4f34de3a64a13a67086247083a67ff3a64de3b23b33a63973a63a63b23a64de3973973a642c3a680043c42d80042c42c3a643c3a673b3c43c53a63a13a63a63c43a67403a13a13a64ff3a63ef4b03a73ef4ff3ef3a64b03a63a63ca3a64f14b24b24f13ca3ca3a64b23a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 150,w 3,w 89,w 5],hints 0x4ce4a04ce4a03974a03d041e39756e4a065e3915b339742c4a04a742c52742c42c52748739739d39d42c5c85c842c3a14a04ce3a14d93a13973a14243a15ab5ab3a13a142c4343a14a04af4af4d14af4ff4ff4af3e839739a39a4af57a57a4af45f42c4304303ea3a13a43a43ca4b14b13ca4b13ca3ca4b13b23973983983ca5b85b83ca3ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64a04a13a65f83a63a65f73973a63a63b33a65ac5ac3a63a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a6⟩,
⟨107,7,[w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 160],hints 0x39756c56e39742c55555542c41e39739d39d3a14d93ad3a13973a13a14243a142c4343a14af4ff4ff4af3e839739a39a45f42c4304303ea3a13a43a43ca56e5703ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64a04ce3914a04ac3974a042c4a742c4a03a14a43a14af4a04af5204b13ca4b13ca4a03a64a13a6⟩,
⟨107,8,[w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 89,w 5],hints 0x56e38b56e30a5a756e39741e39742c52752742c52742c42c52748739739d39d3a156e3ad3a14d93a13973a14243a142c4343a156e4af4af2f74af4ff4ff4af3e839739a39a45f42c4304303ea3a13a43a43ca4b14b13ca4b13ca3ca4b13b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a66ae3a63a66ad3973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64a04a077e7bd7867155b339752742c52742c38c3a137c3a14af57a4af57a4b13ca4b13ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 160,w 5],hints 0x7bd37c4ce3914a04a039730a3975b34a04a05b35ff4ac3974a03973977153975b36765765b377a5b339760b39742c51e42c5274a04a052751e4a742c4a042c42c71242c55539155555571255542c39142c52741e41e42c39739742c41e39d52739739d3a137c3a15ab4a04a05ab6294a43a14a03a13a17183a15ab6754d95ab7715ab3a160a3a15fe3973973a141e3a13a13973a133941e4243a148b3a171242c42c71248b4343a142c3a16fe4a04a04af51e4af4af4a04af62951e5204af3844af4ff6fe4ff4ff3844ff4af6fe4af4af3e83e857a39739757a3e839a4af39739a4af45f45f71242c42c71245f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca4b151e4b14b14a04b13ca51e3ca3ca38e3ca5b86775b85b838e5b83ca60c3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca71242c42c71244e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a63a66fe3a64de3844de4de6fe4de3a63843a64de3973973a63b23a63a63973a64de3b23b33a643c3a671242c42c71243c42d3a642c3a62b83a13a13a63c43a63a63a13a66fe3c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 160,w 89,w 5],hints 0x37c4a05ff4ce4a080f3913974a05b339741e3973975b35b339742c4a04a742c52742c42c52742c55555542c48739739d39d3a14a05ab3a15fe3a13a15ab5ab3a13973a14243a142c4343a14a04af4af5204af4ff4ff4af4af4ff4ff4af3e839739a39a45f42c4304303ea3a13a43a43ca4b14b13ca4b13ca3ca4b13ca5b85b83ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64a04a13a63073a63a66fe3a64de4de3a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a6⟩,
⟨107,8,[w 223,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x39756e3975b34ce4ce5b356e3d03974ce39742c55042c5274ce4ce5275504d342c4ce42c52741e41e42c39739742c41e39d52739739d3a14ce3a15ab56e4cb5ab4ce4ce3a156e3a16b43973973a141e3a13a13973a133941e4243a148b3a17bd42c42c7bd48b4343a142c3a17a34f34f34af4ce4af4af4f34af6294ce4d14af3e83e857a39739757a3e839a4af39739a4af45f45f7bd42c42c7bd45f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4e63ca4b14ce4b14b14e64b13ca4ce3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca7bd42c42c7bd44e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a64de3973973a63b23a63a63973a64de3b23b33a643c3a67bd42c42c7bd43c42d3a642c3a637c3a13a13a63c43a63a63a13a67a33c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a671237c4a03914ce4a078337c5763913973973915275277bd42c42c7bd52752739142c42c77437c4d93913a13a17a34af4af3844ff4ff3844af4af7a34ff4ff3924b14b138e3ca3ca38e4b14b13923ca3ca3847a33847a33a63a67a337c3853843a63a6⟩,
⟨107,9,[w 6,w 1,w 7,w 2,w 0,w 3,w 89,w 5],hints 0x37c30e4ce4ce62938b4a04a062938b4ce4ce30d30c4a04a030b39756e3976295b34a04a06295b356e3d03093974a039738c38c67241e63f39739139763f42c51e42c63f5274a04a063f52751e4a763f42c4a042c63f52763f52763f42c39142c63f42c63f42c63f52739152763f52748748763f42c39739763f42c48739d63f52739739d37c3a14ce3a16295ab4a04a06295ab4ce4ce32c3a14a03a138c38c6b84d963f3a13913a138c38c39739732c3a132c3a132c30432c42463f3a148b3a163f63f42c42c63f63f48b43463f3a142c3a16246244a04a06244af4ce4af6244af4a04af6242f84ce4d16244af3844af6244ff6244ff6244ff3844ff6244af6244af6244af3e83e862457a39739762457a3e839a6244af39739a63f4af45f45f63f63f42c42c63f63f45f43063f4af42c4306244af3ea3ea6244ff3a13a16244ff3ea3a46244af3a13a43343ca4a03ca6274b14ce4b16294b14a04b16273ca4ce3ca3734b138e4b16383ca3923ca37c3ca38e3ca6274b13924b16384b13b23b26383ca3973972c93ca3b23986274b139739863f3ca44e3ca63f63f42c42c63f63f44e42e63f3ca42c3ca6394b13c43c46393ca3a13a137c3ca3c43a26274b13a13a26243ca4af3ca62440a4ff40a62440a4af3cc6243ca4ff3ca6243a64b83a66244de4a04a06244de4b84a16243a64a03a66243086243856243a63843a66243a66243a66246243843846244de3973976243a63b23a66243a63973a66244de3b23b363f3a643c3a663f63f42c42c63f63f43c42d63f3a642c3a66242b93a13a16243a63c43a66243a63a13a66246243c43c56243a64c23a66243ef4af3ef6243ef4c23a76243a64af3a66243a64c43a66244f13ca3ca6244f14c44b26243a63ca3a6⟩,
⟨107,7,[w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 275],hints 0x39756c56e39742c52752742c41e39739d39d3a156e4d93a13973a13a14243a142c4343a14ff4af4af4ff3e839739a39a45f42c4304303ea3a13a43a43ca4b14b13ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a656e56f3a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64a04a03914ce3d03974ce42c4d342c4cb3a14ce3a14af4f34af4d14b13ca4b13ca4de3a64de3a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 275,w 5],hints 0x71538c4a03914ce4a03973103975764ce4ce5766b53d03974ce3973977bd39757667657657678357639760b39742c55042c5274ce4ce5275504d342c4ce42c42c7c042c5273915275277c052742c39142c52741e41e42c39739742c41e39d52739739d3a14ce3a15ab65e4cb5ab4ce4ce3a137a3a13a16bd3a15ab7af5ab5ab6424d93a170f3a138c3973973a141e3a13a13973a138c41e4243a148b3a17c042c42c7c048b4343a142c3a17a44f34f34af4ce4af4af4f34af65e4ce4d14ff3844ff4af7a44af4af3844af4ff7a44ff4af3e83e857a39739757a3e839a4af39739a4af45f45f7c042c42c7c045f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4e63ca4b14ce4b14b14e64b13ca4ce3ca3ca6bc3ca4b16774b14b16414b13ca60c3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca7c042c42c7c044e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a63a67a43a65ac3845ac5ac7a45ac3a63843a64de3973973a63b23a63a63973a64de3b23b33a643c3a67c042c42c7c043c42d3a642c3a632c3a13a13a63c43a63a63a13a67a43c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 166,w 6,w 1,w 7,w 2,w 0,w 150,w 3,w 5],hints 0x41e4a04ac56e4a057641e42c4a04a742c41e42c42c52742c5c85c842c3a14a04ce3a13943a141e3a15ab5ab3a13a142c4343a14a04af4af4d145841e4214214af57a57a4af45f42c4304303ea3a13a43a43ca4b14b13ca4403ca3ca4203ca5b85b83ca3ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64a04a13a64393a63a641f3a65ac5ac3a63a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64ce4a04ce4a039739762939155542c55542c4d93a14ff4af4ff4af60c3ca60d3ca4de3a64de3a6⟩,
⟨107,8,[w 166,w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x56c56e41e42c52752742c41e42c42c5273a156e3ad3a13943a141e3a142c4343a156e4af4af2fa45841e42142145f42c4304303ea3a13a43a43ca4b14b13ca4403ca3ca4203ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a64393a63a641f3a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64a04a057641e52742c52742c38c3a163e3a14af57a4af57a4b13ca4b13ca4de3a64de3a631056e38b56e39739755542c55542c4d93a14ff4af4ff4af6bf3ca6c03ca4de3a64de3a67bd81080a715⟩,
⟨107,9,[w 166,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x31341e56e41e65e5764a04a065e57656e4ac31241e4a041e67242c51e42c6725274a04a067252751e4a767242c4a042c67252741e41e67242c57642c67242c41e42c67252757652732c3a14ce3a165e5ab4a04a065e5ab4ce4ce32c3a14a03a138c38c38c39438c3a138c3a138c38c41e41e6723a148b3a167267242c42c67267248b4346723a142c3a16566564a04a06564af4ce4af6564af4a04af6562fb4ce4d16564af45845865657a41e41e65657a4584216564af41e4216724af45f45f67267242c42c67267245f4306724af42c4306564af3ea3ea6564ff3a13a16564ff3ea3a46564af3a13a432c3ca4a03ca65a4b14ce4b165e4b14a04b165a3ca4ce3ca6694b14404406693ca41e3ca32c3ca4403ca65a4b141e4206723ca44e3ca67267242c42c67267244e42e6723ca42c3ca66a4b13c43c466a3ca3a13a132c3ca3c43a265a4b13a13a26563ca4af3ca65640a4ff40a65640a4af3cc6563ca4ff3ca6563a64b83a66564de4a04a06564de4b84a16563a64a03a66564de4394396563a641e3a66563a64393a66564de41e41f6723a643c3a667267242c42c67267243c42d6723a642c3a665632c3a13a16563a63c43a66563a63a13a66566563c43c56563a64c23a66563ef4af3ef6563ef4c23a76563a64af3a66563a64c43a66564f13ca3ca6564f14c44b26563a63ca3a638c3114ce4ce38c38b4a04a038c38b4ce4ce38c38c4a04a038c63f38c39767239141e39767239155555567267242c42c67267255555567239142c42c38c60338c4d96723913a13a16566564ff4ff6563844af4af6563844ff4ff6566564af4af65a39238c39266a3933ca3ca38c39338c3936693923ca3ca6563844de4de6566563a63a66566564de4de6563843a63a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 257,w 0,w 3,w 5],hints 0x39756e3975b338d56c5b356e56e39738d39742c7c242c52756e5275277c252742c56e42c52741e41e42c39739742c41e39d52739739d71838c4a039156e4a07b55b35b36be3973976435b357670f3973973915275277c242c42c7c252752739142c42c3a137c3a14d956e4d94d96964d93a156e3a14d93973973a141e3a13a13973a14d941e4243a148b3a17c242c42c7c248b4343a142c3a13a17bd3a14d96754d94d97744d93a160a3a17a756e56e4af7a74af4af56e4af6967a72fc4af3e83e857a39739757a3e839a4af39739a4af45f45f7c242c42c7c245f4304af42c43057a38457a4af7a74af4af3844af57a7a757a4af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca5903ca4b156e4b14b15904b13ca56e3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca7c242c42c7c244e42e3ca42c3ca3ca6bf3ca4b16744b14b16444b13ca6093ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a65803a64de56e4de4de5804de3a656e3a64de3973973a63b23a63a63973a64de3b23b33a643c3a67c242c42c7c243c42d3a642c3a63a67a73a64de3844de4de7a74de3a63843a62ba3a13a13a63c43a63a63a13a67a73c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 148,w 6,w 1,w 7,w 285,w 0,w 3,w 5],hints 0x39756e3975b34a44a45b356e3a93974a439742c52342c5274a44a45275234aa42c4a442c52748748742c39739742c48739d52739739d7fd37c4ce4d94a44a44d95b34d938c39739738c5b35b34d93973974d95554d97e042c42c6f555552c4d942c42c6d44a44a44af5234af4af4a44af6965235254af3e83e857a39739757a3e839a4af39739a4af45f45f6f542c42c6f545f4304af42c4304af4fd4af4ff4d94d94ff4fd4dc4af4d94af3ca4a43ca4b15234b14b14a44b13ca5233ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca6f542c42c6f544e42e3ca42c3ca3ca4ed3ca5b84d94d95b84ed4da3ca4d93ca3ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ba3a64de4a44a44de4ba4a53a64a43a64de3973973a63b23a63a63973a64de3b23b33a643c3a66f542c42c6f543c42d3a642c3a63a64d93a64de4fd4de4de4d94de3a64fd3a63a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a63a156e3a138b4a44a438b56e56e3a14a43a16f35fe4243a13973a13a142c3a16f548b4347e042c42c3a148b3a16295fe5ab3a14d93a13a157a3a43ea4af3a43ea57a3ea3a14af3a13a15fe3a23c43ca3a23c45fe3c43a13ca3a13c46d43c53a13a63a63a15fe3a13c43a63a6⟩,
⟨107,8,[w 148,w 131,w 6,w 1,w 7,w 0,w 3,w 5],hints 0x3975be3975b34ce4ce5b35be3d03974ce39742c55042c5274ce4ce5275504d342c4ce42c52748748742c39739742c48739d52739739d7dd4f34f34af4ce4af4af4f34af6964ce4d14af3e83e857a39739757a3e839a4af39739a4af45f45f7fd42c42c7fd45f4304af42c4303ca4e63ca4b14ce4b14b14e64b13ca4ce3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca7fd42c42c7fd44e42e3ca42c3ca3ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a64de3973973a63b23a63a63973a64de3b23b33a643c3a67fd42c42c7fd43c42d3a642c3a63a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a66f537c4a44d94ce4a44d96b44d96b439739763e37c5a94d93973974d95274d97e342c42c7fd5275274d942c42c4d94af4af4fd4ff4dc4fd4af4af4d94ff4d94d94b14b14ed3ca3ca4ed4b14b14d93ca3ca4fd7dd4fe4d93a63a64d937c4d94fd3a63a63a16b43a138b4ce4ce38b6b45a83a14ce3a16dc6b44243a13973a13a142c3a17fd48b4347e342c42c3a148b3a13a157a3a43ea4af3a43ea57a3ea3a14af3a13a16b43a23c43ca3a23c46b43c43a13ca3a13c47dd3c53a13a63a63a16b43a13c43a63a63a16b43a138b4d94d938b6b48073a14d93a1⟩,
⟨107,9,[w 148,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x33939756e3976965b34a04a06965b356e3d03393974a03976b842c51e42c6b85274a04a06b852751e4a76b842c4a042c6b85274874876b842c3973976b842c48739d6b852739739d37c3174ce4ce6964d94a04a06964d94ce4a432c3164a04a438c38c38c39438c38c39739738c4d938c4d96b84d948b48b6b86b842c42c6b86b848b48b6b84d942c42c68e68e4a04a068e4af4ce4af68e4af4a04af68e2fd4ce4d168e4af3e83e868e57a39739768e57a3e839a68e4af39739a6b84af45f45f6b86b842c42c6b86b845f4306b84af42c43068e4af4fd4af68e4ff4d94d968e4ff4fd4dc68e4af4d94af3343ca4a03ca6944b14ce4b16964b14a04b16943ca4ce3ca6ab4b13b23b26ab3ca3973972ca3ca3b23986944b13973986b83ca44e3ca6b86b842c42c6b86b844e42e6b83ca42c3ca6ac4b14ed4b16ac3ca4d93ca37c3ca4ed3ca6944b14d94b168e3ca4af3ca68e40a4ff40a68e40a4af3cc68e3ca4ff3ca68e3a64b83a668e4de4a04a068e4de4b84a168e3a64a03a668e4de39739768e3a63b23a668e3a63973a668e4de3b23b36b83a643c3a66b86b842c42c6b86b843c42d6b83a642c3a668e2bb4d94d968e3a64fd3a668e3a64d93a668e68e4fd4fe68e3a64c23a668e3ef4af3ef68e3ef4c23a768e3a64af3a668e3a64c43a668e4f13ca3ca68e4f14c44b268e3a63ca3a638c31556e56e38c38b4a04a038c38b56e56e38c38c4a04a038c60338c41e6b83913973976b839142c42c6b86b848b48b6b86b842c42c6b839148b48b38c63f38c3a16b83914d93a168e68e57a57a68e3844af4af68e38457a57a68e68e4af4af69439338c3936ab3923ca3ca38c39238c3926ac3933ca3ca68e38468e38468e68e3a63a668e68e38c38568e3843a63a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 743,w 5],hints 0x7bd56e4ce6764a04a064356e56e7124a04a062956e56e5b34a04a05b356e3d06b54a04a038c7153975b339139742c51e42c5274a04a052751e4a742c4a042c52777a52742c39142c42c77a42c52739152752777a52742c5b342c42c77a42c5275b35273a15be3a15ab4a04a05ab5be4a43a14a03a138c6b84d93a18103a13a163f3a138c70b70b38c5b35b33a138c3a13a15b33a138c38c4e13a148b3a177a42c42c77a48b4343a142c3a17584a04a04af51e4af4af4a04af62951e5204af3844af4ff7584ff4ff3844ff4af7584af4af7594af57a5b357a57a75957a4af5b34af4af45f45f77a42c42c77a45f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca4b151e4b14b14a04b13ca51e3ca4b16ac4b13ca3923ca3ca6393ca4b13924b14b15b34b13ca7793ca3ca5b33ca4b175a4b13ca44e3ca77a42c42c77a44e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a632f7583793a63843a63a67583a67583843844de7584de3a65b33a63a67583a64de5b34de3a643c3a677a42c42c77a43c42d3a642c3a632c3a13a13a63c43a63a63a13a67583c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 579,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x38d56e56e5b34a04a05b356e56e38d4a04a042c51e42c5274a04a052751e4a742c4a042c5277b552742c5b342c42c7b542c5275b35273a14ce3a14d94a04a04d94ce4a43a14a03a14d95b34d93a16703a13a15b33a14d932c4d93a148b3a17b542c42c7b548b4343a142c3a17984a04a04af4ce4af4af4a04af6964ce4d14af7994af57a5b357a57a79957a4af5b34af4af45f45f7b542c42c7b545f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b15b34b13ca7b43ca3ca5b33ca4b179a4b13ca44e3ca7b542c42c7b544e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de7984de3a65b33a63a67983a64de5b34de3a643c3a67b542c42c7b543c42d3a642c3a632c3a13a13a63c43a63a63a13a67983c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a67c256e56e6764a04a064356e56e7184a04a070f38d3973915b339739142c42c7b55275277b542c42c3915275277b03a13a16b84d94d963f3a13a180e4d94d979857a57a3844af4af38457a57a7984af4af38a3ca3ca3924b14b13923ca3ca38a4b14b13843a63a67984de4de7983a63a63844de4de⟩,
⟨107,9,[w 6,w 1,w 7,w 285,w 2,w 0,w 3,w 5],hints 0x37639756e39738b5764a04a038b57656e4ac3763974a039760a42c51e42c60a5274a04a060a52751e4a760a42c4a042c60a52741e41e60a42c39739760a42c41e39d60a52739739d3763a132c3a138b38b4a04a038b38b3764a432c31639739732c3a141e3a132c3a13973a132c32c41e42460a3a148b3a160a60a42c42c60a60a48b43460a3a142c3a13766bd32c4ce60a3914a04a032c31a5b35b337a38c39739732c3195b35b337a38d39739760a39155555560a60a42c42c60a60a55555560a39142c42c38b67538b4d960a3913a13a15eb5eb4a04a05eb4af51e4af5eb4af4a04af5eb37651e5205eb4af3e83e85eb57a3973975eb57a3e839a5eb4af39739a60a4af45f45f60a60a42c42c60a60a45f43060a4af42c4305eb4af3ea3ea5eb4ff3a13a15eb4ff3ea3a45eb4af3a13a45eb4af3844af5eb4ff5eb4ff5eb4ff3844ff5eb4af5eb4af3763ca4a03ca5ef4b151e4b138b4b14a04b15ef3ca51e3ca6084b13b23b26083ca39739732c3ca3b23985ef4b139739860a3ca44e3ca60a60a42c42c60a60a44e42e60a3ca42c3ca6094b13c43c46093ca3a13a132c3ca3c43a25ef4b13a13a26093ca3933ca5ef5b838a5b832c5b83935b85ef3ca38a3ca5eb3ca4af3ca5eb40a4ff40a5eb40a4af3cc5eb3ca4ff3ca5eb3a64b83a65eb4de4a04a05eb4de4b84a15eb3a64a03a65eb4de3973975eb3a63b23a65eb3a63973a65eb4de3b23b360a3a643c3a660a60a42c42c60a60a43c42d60a3a642c3a65eb32c3a13a15eb3a63c43a65eb3a63a13a65eb5eb3c43c55eb3a65eb3a65eb4de3844de5eb4de5eb4de5eb3a63843a65eb3a64c23a65eb3ef4af3ef5eb3ef4c23a75eb3a64af3a65eb3a64c43a65eb4f13ca3ca5eb4f14c44b25eb3a63ca3a6⟩,
⟨107,7,[w 253,w 1,w 7,w 2,w 0,w 3,w 220,w 5],hints 0x4a14a156f4ce56f4ce4ad4ad39739742c4ce4d342c55542c42c55552842c42c5283a14cb4ce3a17ed3a13a14d95a93a13a15773a142c4343a14f34b04b04d14ff4b04b04ff4b057b4c94b045f42c4304303ea3a13a43a43ca4b24b23ca3383ca3ca7684b23ca3ca4b23ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a64de3a63a64de4de3a63a64de3a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a6⟩,
⟨107,7,[w 253,w 1,w 7,w 199,w 2,w 0,w 3,w 5],hints 0x56d4a15774a142c4a14a842c52842c42c5283a14a14a53a14d93a13a14d93a142c4343a15be4a156f4a139739742c52842c5283a14d93a14d94a14b04b04d14b057b4c94b045f42c4304303ea3a13a43a44b05c25c24b03ca4b24b23ca4b23ca3ca4b23ca42c42e3ca3c43a13a23a24b23ca3ca4b23ca40a3cc3ca3a64a04a13a64de3a63a64de3a642c42d3a63a13a63a63c54de3a63a64de3a63ef3a73a63a63ca4b23a6⟩,
⟨107,8,[w 131,w 253,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3975be3975774ce4ce5775be3d03974ce39742c55042c5284ce4ce5285504d342c4ce42c52841e41e42c39739742c41e39d52839739d67f3764cb67f4ce4ce3a137c3a137c3973973a141e3a13a13973a132f41e4243a148b3a176a42c42c76a48b4343a142c3a16a04f34f34b04ce4b04b04f34b03764ce4d14b03e83e857b39739757b3e839a4b039739a4b045f45f76a42c42c76a45f4304b042c4304b03ea3ea4ff3a13a14ff3ea3a44b03a13a43ca4e63ca4b24ce4b24b24e64b23ca4ce3ca4b23b23b23ca3973973ca3b23984b23973983ca44e3ca76a42c42c76a44e42e3ca42c3ca4b23c43c43ca3a13a13ca3c43a24b23a13a23ca4b03ca40a4ff40a40a4b03cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a64de3973973a63b23a63a63973a64de3b23b33a643c3a676a42c42c76a43c42d3a642c3a67d33a13a13a63c43a63a63a13a66c33c43c53a64b03a63ef4ff3ef3ef4b03a73a64ff3a63a64b23a64f13ca3ca4f14b24b23a63ca3a65ec37c4a17684ce4a131d57757737c39739731c57757737c39739737652852876a42c42c76a52852837642c42c63267f4d97683a13a16a04b04b06a04ff4ff6a04b04b06a04ff4ff7484b24b237c3ca3ca32f4b24b27693ca3ca6a07ab7ab7683a63a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 220,w 5],hints 0x71556e4a06764ce4a064356e56e7c04ce4ce65e56e56e5764ce4ce57656e4ac5ff4ce4ac37c7bd39757639139742c55042c5274ce4ce5275504d342c4ce42c55578355542c39142c42c78342c55539155552778352742c57642c42c78342c5275765273a14ce3a15ab56e4cb5ab4ce4ce3a156e3a165e8078073a16723a13a17863a13366034d963e63e5a93a15763a13a137c3a13365765763a148b3a178342c42c78348b4343a142c3a17624f34f34af4ce4af4af4f34af65e4ce4d14ff3844ff4af7624af4af3844af4ff7624ff4af5764af57a76257a57a5764b64af7624af4af45f45f78342c42c78345f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a43ca4e63ca4b14ce4b14b14e64b13ca4ce3ca33638e38e3ca3923ca3ca38e3ca3363923924b17814b13ca5763ca3ca3443ca4b15764b13ca44e3ca78342c42c78344e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a23ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a64de7624de3a63843a63a67623a64de3844de4de5854de3a65763a63a65853a64de5764de3a643c3a678342c42c78343c42d3a642c3a62bc3a13a13a63c43a63a63a13a67623c43c53a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 131,w 6,w 1,w 7,w 2,w 0,w 3,w 220,w 5],hints 0x5be4ce5be4ce5be4ce5764ce39739742c4ce4d342c55542c42c55552742c42c5274cb4ce3a138b3a13a16dc37c3a13a15763a142c4343a14f34af4af4d14ff4af4af4ff4af57a4b64af45f42c4304303ea3a13a43a43ca4b14b13ca3383ca3ca6bb4b13ca3ca4b13ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a64de3a63a64de4de3a63a64de3a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a656e4ce7b939157637c63e52742c52742c5ab3a14af4ff4af4ff4b13ca4b13ca7623a631c3a6⟩
]
def nb25 : Array Node := #[
⟨107,8,[w 6,w 1,w 7,w 199,w 2,w 0,w 3,w 5],hints 0x38d5be56c5764a04a05765be57638d4a04a042c51e42c5274a04a052751e4a742c4a042c5277b952742c57642c42c7b942c5275765273a14ce3a14d94a04a04d94ce4a43a14a03a14d938c4d93a15763a13a138c3a14d95764d93a148b3a17b942c42c7b948b4343a142c3a17ba5be5be6764a04a06435be56e70f4a04a071838c39739157639739142c42c7b95275277b942c42c3915275276723a13a18114d94d97723a13a16034d94d979b4a04a04af4ce4af4af4a04af5e14ce4d14af5764af57a79b57a57a5764b64af79b4af4af45f45f7b942c42c7b945f4304af42c4304af3ea3ea4ff3a13a14ff3ea3a44af3a13a44af3844af5c279b5c25c23845c24af79b4af3ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b17b84b13ca5763ca3ca3443ca4b15764b13ca44e3ca7b942c42c7b944e42e3ca42c3ca4b13c43c43ca3a13a13ca3c43a24b13a13a24b13924b13ca66a3ca3ca3923ca4b15f64b13ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a64de5854de3a65763a63a65853a64de5764de3a643c3a67b942c42c7b943c42d3a642c3a62bd3a13a13a63c43a63a63a13a679b3c43c54de79b4de3a63843a63a679b3a64de3844de3a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 131,w 6,w 1,w 7,w 199,w 2,w 0,w 3,w 5],hints 0x5be4ce5764ce42c4ce4d342c52742c42c5274cb4ce3a16b43a13a15763a142c4343a15be4ce5be4ce39739742c52742c5273a138b3a16dc4f34af4af4d14af57a4b64af45f42c4304303ea3a13a43a44af5c25c24af3ca4b14b13ca4b13ca3ca4b13ca42c42e3ca3c43a13a23a24b13ca3ca4b13ca40a3cc3ca3a64de4de3a64de3a63a64de3a642c42d3a63a13a63a63c54de3a63a64de3a63ef3a73a63a63ca4b23a64a04a037c57638c52742c52742c4d93a17833914af4ff4af4ff4b13ca4b13ca79b3a631d3a6⟩,
⟨107,9,[w 131,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x3763975be39738b5764ce4ce38b5765be3d03763974ce3976bd42c55042c6bd5274ce4ce6bd5275504d36bd42c4ce42c6bd52741e41e6bd42c3973976bd42c41e39d6bd52739739d38b38b3764cb38b38b4ce4ce3763a132c3a137c31739739732c3a141e3a137c3a13973a132c30541e4246bd3a148b3a16bd6bd42c42c6bd6bd48b4346bd3a142c3a16a06a04f34f36a04af4ce4af6a04af4f34af6a03764ce4d16a04af3e83e86a057a3973976a057a3e839a6a04af39739a6bd4af45f45f6bd6bd42c42c6bd6bd45f4306bd4af42c4306a04af3ea3ea6a04ff3a13a16a04ff3ea3a46a04af3a13a43763ca4e63ca6a64b14ce4b138b4b14e64b16a63ca4ce3ca6bb4b13b23b26bb3ca3973973443ca3b23986a64b13973986bd3ca44e3ca6bd6bd42c42c6bd6bd44e42e6bd3ca42c3ca6bc4b13c43c46bc3ca3a13a137c3ca3c43a26a64b13a13a26a03ca4af3ca6a040a4ff40a6a040a4af3cc6a03ca4ff3ca6a03a64ce3a66a04de4f34de6a04de4ce4de6a03a64f33a66a04de3973976a03a63b23a66a03a63973a66a04de3b23b36bd3a643c3a66bd6bd42c42c6bd6bd43c42d6bd3a642c3a66a02be3a13a16a03a63c43a66a03a63a13a66a06a03c43c56a03a64c23a66a03ef4af3ef6a03ef4c23a76a03a64af3a66a03a64c43a66a04f13ca3ca6a04f14c44b26a03a63ca3a637660a32c4a06bd3914ce4a032232157657637c30e39739732031f57657637c38c3973976bd3915275276bd6bd42c42c6bd6bd5275276bd39142c42c38b64238b4d96bd3913a13a16a06a04af4af6a03844ff4ff6a03844af4af6a06a04ff4ff6a63934b14b137c38e3ca3ca34438e4b14b16bc3933ca3ca6a03846a03846a06a03a63a66a06a031e3856a03843a63a6⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 0,w 3,w 583,w 5],hints 0x7bd4ce4ce6754a04a06424ce4ce7124a04a03975be3975b34a04a05b35be4ac3974a039741e67241e39781139739763f39741e70d41e42c51e42c5274a04a052751e4a742c4a042c42c77142c48b39148b48b77148b42c39142c52741e41e42c39739742c41e39d52739739d6294ce4ce5ab4a04a05ab4ce4ce6294a04a038c7183a15ab3913a138c3973975ab41e41e5ab39739738c41e41e5ab48b48b77142c42c77148b48b5ab42c42c74b4a04a04af4ce4af4af4a04af6294ce4d14af3844af4ff74b4ff4ff3844ff4af74b4af4af3e83e857a39739757a3e839a4af39739a4af45f45f77142c42c77145f4304af42c4304af74d4af4ff5ab4ff4ff74c4ff4af5ab4af3ca4a03ca4b14ce4b14b14a04b13ca4ce3ca4b16694b13ca3933ca3ca6383ca4b13934b14b13b23b23ca3973973ca3b23984b13973983ca44e3ca77142c42c77144e42e3ca42c3ca4b15b64b13ca5ab3ca3ca5b63ca4b15ab4b13ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64b83a64de4a04a04de4b84a13a64a03a637c74b3853a63843a63a674b3a674b3843844de3973973a63b23a63a63973a64de3b23b33a643c3a677142c42c77143c42d3a642c3a637c5ab5ab3a65b63a63a65ab3a674b5b65b73a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,9,[w 6,w 1,w 7,w 2,w 0,w 150,w 3,w 5],hints 0x38d39738d39738b38b4a04a038b38b38d4ac38d6be38d56e60b3914a04a038b67638b57660b39139739760b42c51e42c60b5274a04a060b52751e4a760b42c4a042c60b52741e41e60b42c39739760b42c41e39d60b52739739d60b42c60b42c60b5c83915c860b5c860b5c860b42c39142c3763a14ce3a138b4d94a04a038b4d94ce4a43763a14a03a13394d93973973123a141e3a13093a13973a13394d941e42438d3a138c3a138d5ab32c5ab38d5ab3245ab38d3a138d3a160b3a148b3a160b60b42c42c60b60b48b43460b3a142c3a15f75f74a04a05f74af4ce4af5f74af4a04af5f73764ce4d15f74af3e83e85f757a3973975f757a3e839a5f74af39739a5f74af3844af5f757a5f757a5f757a38457a5f74af5f74af60b4af45f45f60b60b42c42c60b60b45f43060b4af42c4305f74af3ea3ea5f74ff3a13a15f74ff3ea3a45f74af3a13a43763ca4a03ca5fd4b14ce4b138b4b14a04b15fd3ca4ce3ca60c4b13b23b260c3ca3973972cc3ca3b23985fd4b139739860c3ca3923ca5fd5b838a5b838d5b83925b85fd3ca38a3ca60b3ca44e3ca60b60b42c42c60b60b44e42e60b3ca42c3ca60d4b13c43c460d3ca3a13a12c43ca3c43a25fd4b13a13a25f73ca4af3ca5f740a4ff40a5f740a4af3cc5f73ca4ff3ca5f73a64b83a65f74de4a04a05f74de4b84a15f73a64a03a65f74de3973975f73a63b23a65f73a63973a65f74de3b23b35f73a65f73a65f75ac3845ac5f75ac5f75ac5f73a63843a660b3a643c3a660b60b42c42c60b60b43c42d60b3a642c3a65f72bf3a13a15f73a63c43a65f73a63a13a65f75f73c43c55f73a64c23a65f73ef4af3ef5f73ef4c23a75f73a64af3a65f73a64c43a65f74f13ca3ca5f74f14c44b25f73a63ca3a6⟩,
⟨107,8,[w 47,w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x56c56e39742c52752742c41e39739d39d3a14d94d93a13973a13a14243a142c4343a156e4af4af2fe3e839739a39a45f42c4304303ea3a13a43a43ca56e5703ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4f13a64a04a05b339752742c52742c4d93a14d93a14af57a4af57a6bf38e3ca4de3a64de3a62cd56e64e39752742c52742c4d93a14d93a14ff4af4ff4af4b13ca4de3a64de3a6714391⟩,
⟨107,8,[w 302,w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x56c56e39742c52752742c41e39739d39d3a156e3ad3a13973a13a14243a142c4343a156e4af4af2ff3e839739a39a45f42c4304303ea3a13a43a43ca4b14b13ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64a04a057639752742c52742c38c3a163e4af57a4af57a4b13ca4b13ca4de3a64de3a631056e62939755542c55542c4d93a14ff4af4ff4af6bf3ca6c03ca4de3a64de3a67bd391⟩,
⟨107,8,[w 6,w 1,w 7,w 2,w 826,w 0,w 3,w 5],hints 0x39756e3975b34ce4ce5b356e3d03974ce39742c55042c5274ce4ce5275504d342c4ce42c52741e41e42c39739742c41e39d52739739d7184ce4a067556e4a06424ce4ce7c256e56e6b839739780a41e41e78639739760341e41e39148b48b77442c42c77448b48b39142c42c6964ce4ce4d956e4d94d94ce4a469656e4a44d939739763e41e41e37c3973974d941e41e4d948b48b77442c42c77448b48b4d942c42c37c7bd3a14d93913a17534f34f34af4ce4af4af4f34af6964ce4d14af3e83e857a39739757a3e839a4af39739a4af45f45f77442c42c77445f4304af42c43057a38457a4af7534af4af3844af57a75357a4af4fd4af4ff4d94d94ff4fd4dc4af4d94af3ca4e63ca4b14ce4b14b14e64b13ca4ce3ca4b13b23b23ca3973973ca3b23984b13973983ca44e3ca77442c42c77444e42e3ca42c3ca37c38e38e3ca6ab3ca3ca38e3ca37c5f55f54b14ed4b13ca4d93ca3ca4ed3ca4b14d94b13ca4af3ca40a4ff40a40a4af3cc3ca4ff3ca3a64ce3a64de4f34de4de4ce4de3a64f33a64de3973973a63b23a63a63973a64de3b23b33a643c3a677442c42c77443c42d3a642c3a637c7533853a63843a63a67533a675338438437c4d94d93a64fd3a63a64d93a67534fd4fe3a64c23a63ef4af3ef3ef4c23a73a64af3a63a64c43a64f13ca3ca4f14c44b23a63ca3a6⟩,
⟨107,8,[w 223,w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x56c56e39742c52752742c41e39739d39d3a156e3ad3a13973a13a14243a142c4343a156e4af4af3003e839739a39a45f42c4304303ea3a13a43a43ca4b14b13ca3b23973983983ca42c42e3ca3c43a13a23a23ca40a3cc3ca3a64de4de3a63973a63a63b33a642c42d3a63a13a63a63c53a63ef3a73a63a63ca4b23a64ce4ce5b339752742c52742c33937c3a14af57a4af57a4b13ca4b13ca4de3a64de3a630a56e65e39752742c52742c4d93a14af4ff4af4ff4b13ca4b13ca6ad3a66ae3a6715391⟩,
⟨107,9,[w 27,w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x38b38b37656c38b38b56e56e38d39738d3976be42c6be42c6be52756e5276be5276be5276be42c56e42c6be52741e41e6be42c3973976be42c41e39d6be52739739d3763a15be3a138b4d956e4d938b4d95be4d93763a156e3a13394d93973973133a141e3a130b3a13973a13394d941e4246be3a148b3a16be6be42c42c6be6be48b4346be3a142c3a16ad6ad56e56e6ad4af6ad4af6ad4af56e4af6ad3766ad3016ad4af3e83e86ad57a3973976ad57a3e839a6ad4af39739a6be4af45f45f6be6be42c42c6be6be45f4306be4af42c4306ad4af3ea3ea6ad4ff3a13a16ad4ff3ea3a46ad4af3a13a43763ca5903ca6b34b156e4b138b4b15904b16b33ca56e3ca6bf4b13b23b26bf3ca3973972ce3ca3b23986b34b13973986be3ca44e3ca6be6be42c42c6be6be44e42e6be3ca42c3ca6c04b13c43c46c03ca3a13a12c53ca3c43a26b34b13a13a26ad3ca4af3ca6ad40a4ff40a6ad40a4af3cc6ad3ca4ff3ca6ad3a65803a66ad4de56e4de6ad4de5804de6ad3a656e3a66ad4de3973976ad3a63b23a66ad3a63973a66ad4de3b23b36be3a643c3a66be6be42c42c6be6be43c42d6be3a642c3a66ad2c03a13a16ad3a63c43a66ad3a63a13a66ad6ad3c43c56ad3a64c23a66ad3ef4af3ef6ad3ef4c23a76ad3a64af3a66ad3a64c43a66ad4f13ca3ca6ad4f14c44b26ad3a63ca3a638d60b38d4a06be39156e4a038b64338b5766be3913973976be3915275276be6be42c42c6be6be5275276be39142c42c33932c4d94d932930e3a13a13393284d94d932738c3a13a16ad6ad4af4af6ad38457a57a6ad3844af4af6ad6ad57a57a6b33924b14b132638e3ca3ca33938e4b14b16bf3923ca3ca6ad3844de4de6ad6ad3a63a66ad6ad4de4de6ad3843a63a6⟩,
⟨107,10,[w 6,w 1,w 7,w 2,w 0,w 3,w 5],hints 0x32a39756e3973765764a04a037657656e4ac3253974a039739142c51e42c3915274a04a039152751e4a739142c4a042c39152741e41e39142c39739739142c41e39d39152739739d3233a14ce3a13764d94a04a03764d94ce4a431b3a14a03a13184d93973973143a141e3a130f3a13973a13064d941e4243913a148b3a139139142c42c39139148b4343913a142c3a13843844a04a03844af4ce4af3844af4a04af3843024ce4d13844af3e83e838457a39739738457a3e839a3844af39739a3914af45f45f39139142c42c39139145f4303914af42c4303844af3ea3ea3844ff3a13a13844ff3ea3a43844af3a13a42d33ca4a03ca38a4b14ce4b13764b14a04b138a3ca4ce3ca3924b13b23b23923ca3973972d03ca3b239838a4b13973983913ca44e3ca39139142c42c39139144e42e3913ca42c3ca3934b13c43c438a3ca3a13a12c63ca3c43a238a4b13a13a23843ca4af3ca38440a4ff40a38440a4af3cc3843ca4ff3ca3843a64b83a63844de4a04a03844de4b84a13843a64a03a63844de3973973843a63b23a63843a63973a63844de3b23b33913a643c3a639139142c42c39139143c42d3913a642c3a63842c13a13a13843a63c43a63843a63a13a63843843c43c53843a64c23a63843ef4af3ef3843ef4c23a73843a64af3a63843a64c43a63844f13ca3ca3844f14c44b23763a63ca3a6⟩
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
def fastViews : Fast.Table View := ⟨108,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨811,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 108 = true := by decide +kernel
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
theorem cn800 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 800 11 = true := by decide +kernel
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
theorem mn50 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 811 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 800 11 mn49 cn800
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 811 = true := mn50
def rootViewIdx : Nat := 107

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
theorem target_norm : norm128 (proj128 target) = 0xfffffef0fffffac0ffffee0000000000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfffffef0fffffac0ffffee0000000000#128 : W128) &&
      SignedProjection.vk v == 10 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_10 : ¬ CoreSigned.build SignedProjection.signedOps (0xfffffef0fffffac0ffffee0000000000#128 : W128) 10 vars128.toFinset := by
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

end PEqualNP.Outside.V_meta_110936__k11_aux

theorem PEqualNP.Outside.V_meta_110936__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345450106397323761808798220550144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345450106397323761808798220550144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110936__k11_aux.upper, PEqualNP.Outside.V_meta_110936__k11_aux.lower⟩
