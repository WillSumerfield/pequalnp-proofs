import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127195__k13

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def full : Nat := 18446744073709551615
def target : Nat := 15564677883427282207
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat := 0x40000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001000000000000000040000000000000001
def diagonalGrid : Nat := 0x8000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := 0x360036047743f747c000000000000000000000000000000000d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f000000000000000000000000000000000360036047743f747c000000000000000000000000000000000d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747c0000000000000000360036047743f747cd800d811dd0fdd1f360036047743f747c0000000000000000000000000000000000000000000000000360036047743f747c0000000000000000000000000000000000000000000000000360036047743f747c0000000000000000360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000360036047743f747c0000000000000000000000000000000000000000000000000360036047743f747c0000000000000000360036047743f747cd800d811dd0fdd1f360036047743f747c0000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := by decide +kernel
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := 0x9ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b80d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f09ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b80d800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f360036047743f747c27ff27ee22f022e0360036047743f747cd800d811dd0fdd1f360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e0360036047743f747cd800d811dd0fdd1f360036047743f747cd800d811dd0fdd1f09ffc9fb88bc08b8027ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0360036047743f747c27ff27ee22f022e0360036047743f747cd800d811dd0fdd1f360036047743f747c27ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e009ffc9fb88bc08b8027ff27ee22f022e0
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := by decide +kernel
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,17361641481138401520,18374966859414961920]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words rootClique (rootState 7 u).bin = true := by
      change Matrix.binateClique roots rootClique 7 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [20, 28, 29]) run (by decide +kernel)
    have two : successiveDrops target 0 [20, 28, 29] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩

theorem lower10 (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 10 ≤ s := by
  obtain ⟨b,u,total,binMin,notMin,_⟩ := counts ok
  omega
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 1024
    let tail := s >>> 10
    if code < 772 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-772]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 6 (code/512)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact

end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x13,0x63,0x23,0xc3,0xf,0x43,0x4b,0x83,0x17,0xa3,0xb,0x2db2820,0x1d71400,0x7,0x610504,0x6b,0x1b,0x47,0x53,0x5b,0x1d71410,0x904510,0x2f,0x510608,0x33,0x8b,0x504920,0x2b,0x93,0x27,0x103,0x1410504,0x2208610,0x611440,0x2a2c904,0x73cd30,0x60a280,0x37,0xd3c70c,0x4f,0x2282820,0x57,0x3860904,0x183,0x109,0x2aba690,0xd3,0x209,0xb3,0x149,0x2282104,0x67,0xab,0x3b,0x2a38d30,0x173cd30,0x9b,0x2883040,0x211,0x2882208,0xd,0x73,0xd71440,0xa5,0x15,0x25,0x145,0x105,0x169,0x2183040,0x2aae30c,0xa9,0x111,0x2104510,0x151,0x26b2820,0x87,0x141,0x143,0xc9,0x205,0x35,0x1f,0x34b2820,0x123,0x19,0x2d,0x165,0x281,0x230c610,0x95,0xe9,0x3871410,0xcb,0x119,0x1410608,0x1443080,0x1d3c70c,0x29,0xb5,0xb9,0x291,0x2a28600,0x289,0x3a2c904,0x115,0x171,0x45,0x129,0x2690504,0x2a28904,0x2db2880,0x4d,0x191,0x55,0x85,0xa1,0x131,0x273cd30,0x3041410,0x89,0xc1,0xd1,0x181,0x9228b0,0x373cd30,0x3a3cd30,0x59,0xb1,0x8d,0x99,0xc5,0x155,0x1d1,0x221,0x229,0x285,0x3a38d30,0xe5,0x121,0x50492c,0x510638,0x230c904,0x2a2a200,0x3df3490,0x3df3860,0x69,0x91,0xe3,0xf1,0x139,0x161,0x1c1,0x251,0x2a1,0x501,0x738600,0x1d71440,0x3082104,0x3490504,0x3d71400,0x39,0x49,0x65,0x75,0xd5,0xd9,0xe1,0x163,0x421,0x2df3860]⟩
def extraWords : Array Nat := #[0xfffffffff0f0f0f0,0x5555555555555555,0xffffccccffffcccc,0xfafafafafafafafa,0xeeeeeeeeeeeeeeee,0xffccffccffccffcc,0xfa00fa00fa00fa00,0xfff0fff0fff0fff0,0xdddddddddddddddd,0xff00ff00ff00ff,0xffffff00ffffff00,0x5ff05ff05ff05ff,0xffffaaaaffffaaaa,0xaa00aa00aa00aa00,0x55ff55ff55ff55ff,0xfaf0faf0faf0faf0,0x3333333333333333,0x1111111111111111,0xf0f0f0f0f0f0f0f,0xffffffccffffffcc,0xffffeeeeffffeeee,0xf0f0f0f,0x8888888888888888,0xf000f000f000f000,0x5500550055005500,0xccffccffccffccff,0xdd00dd00dd00dd00,0xcc00cc00cc00cc00,0xffffffff,0xfafafafaf0f0f0f0,0xffff0000ffff,0x2222222222222222,0x5050505050505050,0xffaaffaaffaaffaa,0xf0f0f0f00000000,0xaaaaaaaa00000000,0xfff0fff0fff0fff,0x3300330033003300,0xddccddccddccddcc,0xf0fff0fff0fff0ff,0xfaaafaaafaaafaaa,0xddddccccddddcccc,0x5555000055550000,0xc8c8c8c8c8c8c8c8,0xcdffcdffcdffcdff,0x505050505050505,0x5555550055555500,0xff00ff00f000f000,0xffff0000f0f00000,0x33003300330033,0x5ff05ff00f000f0,0xfffffffffaf0faf0,0xf000f000f000f,0xffffffffaa00aa00,0xf000f000f000f00,0xddddddccddddddcc,0xf0f0f0f000000000,0xffffffaaffffffaa,0xff55ff00ff55ff00,0xfff0fff00f000f0,0xffffff00fff0ff00,0xff00ff0fff0fff,0x50f050f050f050f0,0x55ff55ff00000000,0xaaffaaaaaaffaaaa,0xc800c800c800c800,0xfffffffffa00fa00,0xff55ff55ff55ff55,0xfffffa00fffffa00,0x333300003333,0xccc0ccc0ccc0ccc0,0xd0d0d0d0d0d0d0d0,0xf0c0f0c0f0c0f0c0,0xfcfcfcfcfcfcfcfc,0xf0f0f0f0ffffffff,0xfafafafa00000000,0xfafafafaaaaaaaaa,0xfeccfeccfeccfecc,0xffffffffff00ff00,0x555055505550555,0x5555555500000000,0x555f555f555f555f,0x5577557755775577,0x55ff550055ff5500,0xa0a0a0a0a0a0a0a0,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xccccccccc0c0c0c0,0xdd55dd55dd55dd55,0xdddd0000dddd0000,0xfaeafaeafaeafaea,0xff00ff0000000000,0xffddffccffddffcc,0xffffccccf0f0c0c0,0xffffccccfcfccccc,0xffffccccffffc0c0,0xff000000ff0000,0x5544554455445544,0x5555554455555544,0x5f5f5f5f5f5f5f5f,0xaaaaaaaaa0a0a0a0,0xaaffaaffaaffaaff,0xccffccccccffcccc,0xcdffcccccdffcccc,0xffccffccffc0ffc0,0xffffaa00ffffaa00,0xffffff00ffff0000,0xffffffccfff0ffc0,0xffffffccfffcffcc,0xaa00aa00aa00aa,0x133013301330133,0x537053705370537,0x5ff05cc05ff05cc,0xf3f0f3f0f3f0f3f,0x5555555550505050,0x555555555f5f5f5f,0xddffddccddffddcc,0xeaeaeaeaeaeaeaea,0xfa00fa00f000f000,0xfac8fac8fac8fac8,0xfaf8faf8faf8faf8,0xffaaffaaff00ff00,0xffff5500ffff5500,0xffffaaaaffff0000,0xfffffeccfffffecc,0xff000000ff,0xff00aa00ff00aa,0x5ff000005ff0000,0x5ff05ff00000000,0xa0a0a0a0a0a0a0a,0x1111000011110000,0x3333000033330000,0x4444444444444444,0x5550555055505550,0x5555444455554444,0x55aa55aa55aa55aa,0x55ff55aa55ff55aa,0xaaaa0000aaaa0000,0xaaaaaaaaffffffff,0xdcdcdcdcdcdcdcdc,0xddeeddeeddeeddee,0xddffddeeddffddee,0xeeeeeeeeeaeaeaea,0xf5f5f5f5f5f5f5f5,0xf8f8f8f8f8f8f8f8,0xfc00fc00fc00fc00,0xff000000ff000000,0xffddff00ffddff00,0xfffafffafff0fff0,0xffff4444ffff4444,0x555500005555,0xf000f000f000f0,0x3ff03ff03ff03ff,0x4cc04cc04cc04cc,0x50f050f050f050f,0x515051505150515,0x5ff04cc05ff04cc,0x5ff05ff0fff0fff,0xfff0fcc0fff0fcc,0x1515151515151515,0x550055005f005f00,0x55005500ff00ff00,0x5500555555005555,0x5555555555ff55ff,0x55555555ffffffff,0x555555ff555555ff,0x55ff000055ff0000,0x55ff55ff50f050f0,0xaaaaaa00aaaaaa00,0xaaaaaaaaaa00aa00,0xaaffaaff00ff00ff,0xbbbbaaaabbbbaaaa,0xc0c0c0c0c0c0c0c0,0xcc44cc44cc44cc44,0xcccc0000cccc0000,0xcccccccc00000000,0xccffcceeccffccee,0xddd5ddd5ddd5ddd5,0xdddddd00dddddd00,0xdddddddddcdcdcdc,0xddffccccddffcccc,0xf0f00000f0f00000,0xf5fff5fff0f0f0f0,0xfafaaaaafafaaaaa,0xfafafafafaf0faf0,0xff00aa00ff00aa00,0xff00ff00aa00aa00,0xff11ff00ff11ff00,0xff44ff44ff44ff44,0xff55ff44ff55ff44,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffc0ffc0ffc0ffc0,0xffccff00ffccff00,0xffccffccff00ff00,0xffeeffeeffeeffee,0xfff0ff00fff0ff00,0xfff0fff0ff00ff00,0xfffcfffcfffcfffc,0xffff000000000000,0xffff04ccffff04cc,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xffffccccffff0000,0xffffddccffffddcc,0xfffff000fffff000,0xfffff0f0fffff0f0,0xffffff00ff00ff00,0xffffffff00f000f0,0xffffffffa0a0a0a0,0xffffffffaaaaaaaa,0xffffffffc0c0c0c0,0xffffffffcccccccc,0xfffffffff000f000,0xfffffffff0f00000,0xffffffffffff0000,0x33003303330333,0x3300330f3f0f3f,0x55005500550055,0x55005555555555,0xff00ff55ff55ff,0x50505050f0f0f0f,0x505555505055555,0xfff0f000fff0f00,0x1100110011001100,0x1111110011111100,0x1111111110101010,0x1111111113131313,0x1111111115151515,0x111111111f1f1f1f,0x1111111155555555,0x1111555511115555,0x1155115511551155,0x11ff11ff11ff11ff,0x1313131313131313,0x5454545454545454,0x5555550055550000,0x5555555555005500,0x5555555555550000,0x555555555555ffff,0x55ff00aa55ff00aa,0x5700570057005700,0x5757575757575757,0x5f005f005f005f00,0x5f5f5f005f5f5f00,0xa8a8a8a8a8a8a8a8,0xaa00aa0000000000,0xaa00aa00ffffffff,0xaaaaaaaa88888888,0xaaaaaaaaaaaa0000,0xaaaaaaffaaaaaaff,0xaaaaffffaaaaffff,0xaeeeaeeeaeeeaeee,0xccccffffccccffff,0xcceecceecceeccee,0xd5d5d5d5d5d5d5d5,0xdddd5555dddd5555,0xddddddccddddcccc,0xdddddddd55555555,0xddffcceeddffccee,0xecececececececec,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeeeeaaaaeeeeaaaa,0xeeeeeeeeaaaaaaaa,0xeeeeeeeee0e0e0e0,0xeeeeeeeeecececec,0xefffeeeeefffeeee,0xf5f50000f5f50000,0xff00ff00ff000000,0xff00ff55ff00ff55,0xff00ffffff00ffff,0xff50ff50ff50ff50,0xff550000ff550000,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xffaaffaaaaaaaaaa,0xffccffccf0c0f0c0,0xffccffccfcccfccc,0xfff5ff00fff5ff00,0xffff000055550000,0xffff00aaffff00aa,0xffff5555ffff5555,0xffffff00ff55ff00,0xffffffff50505050,0xffffffff55555555]
def pd0 := pageBank extraWords 12 3 9 #[0x7ebf7fc]
def pd1 := pageBank extraWords 11 66 17 #[0xafd056e84ff427da11fd08fa80bf405f21d7d8fdec2bf615bb13ed88fac0bf605f3,0x2fc80bec93f6177b03bd86dec23f60dfb0efd917ec13f60bfb1dfd0ebe87ff43f7a,0x3bd457e837f41b7a18fd047e873f40dfa0efd117eab7f495fa55fd027e85ff40bfa,0x5cfd27fe8e7f403fa017d587eb5ff449fad5fd49fe82ff4177ab6fd68feabff407fa,0x323f5b5fa]
def pd2 := pageBank extraWords 10 423 27 #[0x882b541109f28041d7d0083f7a0102bf402056e80413ed00823ea01075e4020fdc8040af900815b20104fa40208f880002fd00001fa,0x4800be409017c80002fc87c3a7a05075f40a0fde8141d5d0283f3a0002bf4130eb68261fad04c15da0982b34110eba8221fb504415ea,0x280be40004fe8041dfc8083ff90102bf20209fe40411fc80404f201147e40b015c80602b900857720400be406017c80419f911005f2,0x1200be40028fe81602bd00c057a0680af40d015c8042bbd000577a0400bf406017e81c02f908805f200067f400227e80802f900121fa,0x9bf40408fe80a11f500041fa00845d42408fa81611b5034236a08a12d40808fa81c11f508823ea0889bd40408fa82220f500404fa,0x1204fb41311b681613ad00c275a0684eb40609f681c13ed08827da098dfb40509f682682ed00422fa01846d400425e81011fd01823ea,0x202b7428056e80a0add06815ba051bb7466056e802136d00046fa0184ef40809f680c13fd0006ffa0204fb40509fe80082fd04c15f9,0x702bf40e056e8440add01015fa000a3f405057e8001afd000ddfa3302bf400337e8141dfc80414ba1202b7403054e81a0a9d028c33a,0x1107ef400895e8081fbd0143f7a00402f4007f5e8020a7d09015fa0582af40b054e8060abd034157a05186f40030de8100add01815ba,0x5874f4030e9e81a1d3d0203afa03075f40e0ebe8441d7d0103afa0012df4050ebe9161d7d0043e7a1207ef4080fde80c1fbd0383f7a,0x683ae6000876c000ffd001bbfa00811b603025ec0007fd82009db03013f600177e802057d8200bfb02017e600097e8481d7d00117fa,0x280bf20242fe41202fc80013f900059f4000f76c00a5fd000fd7a0080cf600235e80097bd00c117b000d7f401033ec0032fd02c1d7b,0x400bf21c017e40c02fc83805f91100bf2020cfe40019fc91005f95680bf24a017e4aa02fc81005f901087f20010fe52002fc85c05f9,0x9000bf293017e41602fc82c05795b00bf2d1017e55e02fc80c05f90180af28a017e41a02fc8340579010aff20215de63a02fc86005f9,0x2017e4050bfa80a12fc80025f96400bf2da017e4b802fc93c05f91c80bf201017e402027cac005f96b80bf224017e5aa02fc808a3f9,0x817f40102be80a24f902c0b7a0a816f4000ade80605bd0340b7a0c017f40802fe80108fd00189fa02873d40602fe80a0ef90100bfa,0x4013f40802768081cfd01809fa020b3f4010bfe802177d00c2f6a0685ef400655e81017fd0182fea002fff4040bfe80091fd0e40bfa,0x6956f40065de80c55fd00181fa0041ff400327e4004cfd00409da00811f401023681604bd00c09fa01812f40d025e80807fd0000ffa,0x359f400665e800c1fd000edfa001dbe40b255e8064abd034957a0024bf40063fe80c4afd08895fa003e3f4006a3e81655bd00cab7a,0x403bf406077e80010fd0401dda00043b40e07fe4000ffc80444fa1d08af4001d5e81622bd00c457a0688af422077e8440ef90881dba,0x3063f408037e8b80efd0041cfa003e7f436073e800367d02c1dfa0583af403075e81a0ef90341d7a0683ae46a075e8006abd0601dfa,0x1872d40066de8101cfd00213fa030e7f401037e802067d01849fa0a01af4000a5e81606bd00c0d7a0681af40624fe80c56fd000adfa,0x342f4030c5e81a18bd00053fa00097f2081cf6802087d02049fa05822f403047e80608bd034117a0411ff4082bfe80057fd00438fa,0x42bf40101be80639bd004077a0080cf403125e8168abd0022dfa002ebf40d49de8020d3d034497a06aeaf4010c36800d87d02c317a,0x3d093f4003d7e8001efd07849da0007bb4005dfe80115fd00153fa2782ef401059e81624bd02d537a00365f40062fe800b8fd00185fa,0x31bf40026fe80031bd00061fa00197f401189e802307d004b0fa00995f400675e800c3fd00217fa003eff401123e8f824bd000f97a,0x697e80110fd001f9fa001aef4008bfe800aafd13cb8fa]
def pd3 := pageBank extraWords 9 772 34 #[0x2417c4082404f2060901588402405f20c0901788000404f9000b015e4000c0579000d015e4000857790008017e4001805f900000cfe4000013f90002057e4000005f9,0x80209f44002427f9020208be400090979100208fe400084df90000097e400082cf1000217dc8080c0472003b015c800a805620608015c8081804f20027017880008ddf1,0x42b055e41028c379000230de5100815b10019057e4006415b90028017e4280815f10009057e4006805f9000f057e400001ff9000211be4180827790c0209fe400086ff9,0x7017c8401005d20c04017c8081404f21005017c8000412fa000304da8002013fa000604fa8001013f20202053e4014415f91602055e4180815791a02055e468081571,0x17de8080c047a003b015e800a8056a00001dde80000556a0608015e800086bf90206013e8000865f9160e015c8004005d2000d0cdc800004fea02040134818100572,0x4107c8007823ca00ac08da85838236a1a0e08d88004023ca0211133a8081022ca000708fa8401023ca0811137a8084440ea1011107a8204441e200020b3e4007805d2,0x1133e8000c4d6a020408b681810236a000708fe8401023da0c0408fa800104dfa020508ba8401423ea0005137a8201423e20001103e8000c416a0008107e8001841ea,0x21305364008c14f90613055e4284c15f9001a09fe4184c465a0c1311b685838275a1a0e09d48184c6f5a0a1311b68284c6fda0203089a80001597a060808da8081822ea,0x811b681820275a020609b68001846fa0013197e400046eda00031bde81810275a000709f68301027da020509b68001446fa100509f6800146ffa080509f48004827f9,0x41054e8010415320204052681810153a02280526818a0153a0205052e8201415b25005056e8086814ba061a054a8206815ba0a1a056a869981532020309968000c467a,0x205053e8401415ba0805057c800a00bfa0012057e4000434fa00030d5a8001035fa00050d7a80034cd72008b057e40078159a00ab056e8080c143a000a3fce8019c152a,0x20de8000083720608054e8081814ba160e054e8004015da1a0e054c80040159a0204053681810157a0007056e84010159a0c04056e800b815f9000114368000c517a,0x70fde840103f5a0c040fde808143e7a10050fde820143f72000a0b3e4007815da000055fe8029415f90203051e80000ff7a0067055a80104157a0041055c80000cf6a,0x100eb680001f4fa06040e9e8001c3afa10040eb6830103afa0003259e8002096da000625be840143afa08050ebc8012c0afa001e0fd6808183e7a00100fd6808103e5a,0x3175e800205dda0006177e800142cfa00051afe808100ad3000702fcc40100bd30005177c8000424fa0008097e8001025f2001e0eb6818203a7a160e0e9e868383a72,0x4df68000080fa000b07de800341f7200040b368080c085b0004235e800040edb000303dec000019fa06080256c00106bda02060236c00180fbb0004197e800045cda,0x9247e4001013f9000504fa40001c1da0000517e80001fb7a00030b1e800048c7a000088de800208d7a00031ade800182cfa0001193e80038fd7a000e4bdc8002c215b,0x910fe400e413f9000104fe4000412f9000b04de40024b579000304fa4000c1379000304da400341379001804fe4002013f900090dfe4000037f9000604fe4001813e9,0x205013e4005405791005017e4201405f1000510fe408090af90096015e440090bf900bd017e4082404f9005a015e418240569000915de4402405f9001b017e4302405e9,0xc0210fe4044c05f9000110b64002c4379000310de400344379000810f64001843f90000467e4043c05790217013e4185c056900ca015e4405c05f90c17017a402fc05f9,0xc7017e4012833f90000777e4035004f900cb015e4030005f9020401364181005791a04015c4001c05f9100401764301005f9020210b64047c04f9060210de4400843d9,0xe0cfe4003833b9000013fe4009c33e9000013fa4045005791644015e402b805e900440cfe4011033b900d6013e40330057900c1017e401d805f10000817e4024805f9,0x100176400e80579440e017c5103805b1002b0cde401ec05790027017a4013c33f900010cbe4002c337900030cde400343379007b0cde4002033f9001c0cfe4001833f9,0x206013e4a01805790014015e4581805790606015e4681805790c0215de4312405f90006317e40000c5f90c18017e4401805f90036013e4583805791a0e015c401a80579,0x208013e4582005790608017e4182005791a08015e4400857791047017e400210df90000437e4087004f9061c015a403340579101c017e40000b3f90c39017e4081805f9,0x243de408340479003b017e400a805e90202159e401445779760215de400ec0579002a015e550085769002a015a4086004d900d8013e4034005790618015e400a405f1,0x11b015e400005ff99e0b015e4082c0479000b17de400085f79000017de4036404f900c5017e402e005f100c2017e4000207f90203013e418e405790203015e4080c0479,0x787e4031805f90031015e400c005f9000039fe408c404790230013e4096004f9000139be40338057900c3017e400020bf9007c015e401e805f9001e0176402ec05f9,0x805097c400e425f90001097e4000424f9000b095e4000c2579000d095e4004907790018097e4002025f90006097e40001c7f90004097e4034805f9000078fe401ac0579,0x160402dc8a8100b72060402dc8201c0bf2000702fc840100bf2100402f48201439e20c0402fc8201459e202050bba800542f6a10050bfa8081424f90015095e4401425f9,0x1605075c800541d723005077c840141df2001002fc800400bd2000507fc408100ada0015025e868100b72000702fe840100bda004c02fc808100bd2020402bc808100ad2,0x103902f6808200afa1005127c858200b7a2a0802de80054117a060802de868200b7a100523fa84014aff20000767e4000588fa02050e3a8401439ea020602be808141cf2,0x231029e808c00afa0001863e80814caf20205123c800780bf2001e02f48082c0a7a0215029e800042a7a0203029e808340a7a021802b680054317a002902fc800144bf9,0x2030bda8080c2e6a020d0b9e818202f6a1a080bde808182fea02060bba868182f6a02040bb6818102f6a00070bfe840102fda0c040bfa8000522da000848f6801340bf2,0x2806025e80050097a1606025e81818097a1a06025e80018f1fa000603fe830100fba000603ee8401809da0204163681810596a0007167e8401059da0c04167a808c02efa,0x8267685820095a0608027681820095a1a0802568002021da00000876840108fda02040e3681810396a00070e7e8401039da0006267e8081809da0206023e8081808da,0x103f6800040efa000103b68002c0f7a000b03ce801140f7a000303fe8000c0f7a000d03de800400fda0007217e801380ffa0007067e4000019f90208023681820097a,0xf76808c4085a02300236800043cda02042c368082c085a020302368000c997a020302568080c087a0203021680834085a020403b6818100f7a0004067e4010c0efa,0x2207fe400e81d7244100774910381ff1002207fc4000141f90076507c40035257a00004cfe40001ebf9000076fe4002cc9790003325e40034c9790006327e40001edf9,0x307de400341ff1000d07de400341f71000f53de400601ff9000807fe400181ff9000f0cfe4003c33b9000f1ff6400007fd9000f377c4080c447a003a075e8008821da,0xb08768002c215a0003085680034215a00060876800d81ef9160e07de468381f71006a07de400401fd9000e1ff6401701ff9000107be4003c80f9000b07fe4002c1f79,0xe12fe418201d7a0206073e800501d7a0c18076e8000420da000b085e8000c217a000003fe8001821fa00360836858401d5a1a100754801a8215a005c0876800d020da,0x140c5e8001853fa000612fe40050117a006b075e8082c1c7a6c0b071e800d8167a0203071e808341c726c0d071c8002c1d7a000d075c808601cda0618075e800a41df2,0x214031e80004287a020b031e8080c0c7a020d031e8081892da001424de80018b7fa0006397e40818acfa00142b5e80018f3fa000629fe4002cad7a000029fe4081830da,0x6082bde80020a5f9000b2bde80034af720000297e4080c386a06080e5a80001d7f9000626fe808c40c7a00018c3e8081860ba020632be8081848fa00060f7e800183dda,0x20b0c168080c305a020d0c168000452da000314de80000a1f9000112b64002c4b79000312de400344b79000826f6800203dda06081cd68080c107a0608125e818208f6a,0x950f7680001bff90000537e4002d557a000b0f568002d4d79000070fe40001d5f9000326de80004bc7a0203181e8080cca7a0203121e8000c3d7a00030f56800343d5a,0x1ede800007df900003a7e400047a7a00012f9e8000632fa00011f3e40004c07a000134be800051efa000186be80004e8f9000074fe401f03d5a007a0f7680078efda,0x797e40001bdf900005cf68000149f9]
def pd4 := pageBank extraWords 8 746 41 #[0x180416788012020b3c420304808c43040240562081812027100000017de400101808f20000ec057900005402b4800608015e400103009f20000004fe9000002097c80000304da400004027f200001813e9,0x160fbc80000d07dc40030108cf200300846f9000c0437bc8c080209d44c040104fa200002446f9000c1213b4800c0909fa4000048dff20008084cf9000002127c800008097e40001c00ac40018082c71,0xa8040ab480ce02055a40410102ae200019c056900008202b8801a19054c400114009b20018a005790814040a78805005017c400104829f2001824156900005009fc80021a013e40030d00ad200010014f9,0x180e02d9000a020b3c4005010d7e20000242cf9000406093500060804da8000048d7f200081812ea000408096900060404d8800003827e400401013d200180809f100002f055e420301028f2000008ff71,0x810222061000e11107890040888384000000716a000c04163c8006021ade400601059f200080864f9002c2002a90008020b34420302008a400081c04d2000c0e02b90c100401548004010d7a210301004d2,0x8100a1161000e0508f8900402847840020144de20004062035000608105a800103081d400081040d2000c0820b1000007107c800802083a400301041e2002c2011a500020708b2820408899940038444daa,0x14460a7c80001a11be40030d04ed200286827e900040626350406040892800103845b400181c236a0000220cfc8c100408d28206020459400301c23aa000408266d000604135a80000389b740008144cea,0x2014340ad100060811968001098c9b200008c64f9000406372d00060709d680060384f3400401446da00040a376d000e0509f480000908df20000486ff900102413e88406130516400311828f210284c14d9,0x4081a6d0006040d5a80000386b740000685df900040a1a750008050d7880005102b720002c4152a080c080a0d040628050682040282924114014149a080c340a1504081a052686040d02a5410286814aa,0x1820080a8d040c040526800117029b20018b815790000000cfc8002031416800505059f210201414d2001c0a0ad9200805056480051702be20008a00ada0004240a7c800028097e40000d059f200080c346a,0x2096056d0002070f9682060207cb400301c3f3a08100a1f29000e050fdc90040287ea40018282c79000000b1b50082a3055c400020a8ee2005840151a001014166c84060405168001038293400181c153a,0xa0cf90008051af48001028b9a40040145dd2000024167c8000121afe400102049a400001c25f200200812e90016100e96800303874f43040103a5a00180e1d5d0006082596800702875e48020143ad2,0xe46bd0000010636800001832f40040108d5a000c0835ad000c040b3680010301d3600001819ba000408326d000007196e8001018b8b40018205d5a00040c2e6d00002e197e400402859a400081c0ad3,0xe09fc80100404f640000206ff200301013e900040a097480001504da400802827d200001437e900100a09f08000320b3e4000081fab400002d375a000c08162d0002042316800003859b400080c0e5b,0x40c097480280604da40000a026d200581813690018125ab4801a0604da400624827d200306013e900200c09f48002092436400304922d200402491d900181248f480020404b6400302026d20068101371,0x20125abc80060804fa400304026f2001820136900341009bc8002090dbe40030486ed200402437b90000021b7c8000030dda40000686ef200002037b900040c097c80060604da40061c827d200081813e9,0x416093c80000059de400104968f200025013790004060974800203049e40031c826d200080c13690004060934800009155a400106824f200086012d9000c3009b480002904fc400104025f20058201379,0x4122b3c80003b04de46080480ad20040245779000436027c80061b015a40080d80b7210302404e90018122bb480020910b6400304886d200402443d900181221f4800231049e400118025f2000824b0e9,0x18202e02b4840c17013a40010a808f200a820057908100a0268802a04015c40070280be280201405d100040a216c80001510de400802887b2000a58047902581002bc8002bd013e40004a00af21018240469,0x81808026cb40c04015c40060380b72101808425918200421ac840c0210b6400105884b200080c425900041a212c80060810d6400103085b200005043790000068cb4800006467a40008d00af210185c0469,0xf627b480000113ba40000589ed200033c4f6900001a27b4800027077a4000220bef20002b833e900008827f48406040116420d02008a200081c04d9000c0e02bc801a07015c46080200ab2d040100551,0x882002e880003b0cde400015066d200009c5769000406193c8006080cde40010e065f2001870336900203819dc8002060cbe40001b065f2006838337100002019ec801a0e0ccc40000089df200000c4f69,0x818042b3c80005d015e40061500ad210312404d90018b602f8800206313e400000989f210306004d900185202f8802808015e40000418bf201b02c047900001c2fbc8016100156400d0800aa201d0380571,0xc1086bc84061c011a46080e00ad2000004b2f900000659b48000082cfe423103008f2000818e6f908500c023c80000631de40010a008f2000000c779082c0c023c80000617de420303008f21068180479,0x762fbc80022a011e403b1500ad20008a8046900005451b480ba2a015a42030c008b20008a404d1000c5202b880000817de420304008f20040090f7900205402bc80102a015a46082380ad200002165f9,0x2b47c80011e015e4000000e3d200002c716900007002b480004f17de4000008bcf200000071790000702fb48000001c5a40012f008f21018c00479000406733c800202439e40005f00af20008ec0479,0x410127c801608095e40030404af2006820257900202483bc800206093e400102049b2006810257100000e12fc80100409764000003bef20000f4057900047a023c80025f011e400130008f20009a404f9,0x8100a1268802a04095c40070284be280201425d1000462123c800230093e400000b95f200082c2479000000e4bc800203091e400106848f2000849067900017812bc80002a095a40010c049b20000a425f1,0x209805e92c100402d4aa0802016a43040100b5200202005e920080523f08204028718400381439e240100a1ce1040c0402b48006038176400381459e200042a1735002a080bda80010a848f200a8202579,0x8100e0569000805067c404303815e400081c0bd200040e057900020702b4800b03816e400581c0b3201140e05b9002a0702dc800303816e400801c0bd2001c0a42f1000e05067c400002833e21040100ad2,0x600a0ff880100507fc40010a810b41068100a5200040e056d00001503de800d03816e400001419f900541004ad34100402d4823102014a41180100ad200043c05690416040294821502014a41018100a52,0x2a25bc80104d02f480080f017a4004014a5f1082c0a0e39000215071c821802839a40028384bf1000420056900161002dc800003817e401a0400ad2002c2005a900020507bc400b0283ee20000541f71,0x8340c17350406040b9280010385db400181c2f6a00002e0cfc8c10040bd282060205d9400301c2faa00047a053d0002051f3e400000ba1f200f1dc0bd202543c05e90002150c16800114815a40008144ad9,0x28079d008a0603ce80030301e740068180f3a00182007cd000c07066e401404012b4101810584a00040e2c6d000607165a800016033f2304010594a0818082c65000c07166a80010b8f9f21018c02e6a,0x80c0c042d041a0602168001031e1b4000050f17a00000c07dd000006387e40010301db40000500f7a002c0c079d000006067e42060201d340218180eba00040c07cd00020603ae80010301d3400a0180f3a,0x80c10042d0006082656800304042b400002c215a18200847a50406040e12800103871b400181c396a0000380cfc8c10040e52823103010b41030c0089a00040c1e6d042806021680010a010b4105818085a,0x200cec800042067e400027033f200001c5bf90000020cec800001063e400000831b200003102f90000160cbc800003067e400001832f2000034197900001880bc80000c4c7640000626bf20000b419f9,0x406072d00020d039680001a01db40058400f1a000c2007ad000207213680030390ad40009380eda002c9c079d00007d03de8000039bff200010c18f900040e0c6c801607064e400022832f200181c1979,0x80c60042d0002030f1682030201cb400081018d9000c080cbc800231039680011801d3400081cb0da000416072d00860b038e80010581c340009140e5a000406076d008603039e80010181eb400080c0e7a,0xe81c0fb880000e447c40220803fa201103c80f10000740fb880000f447c400006a66f2000001e9f9000000f7bc80023d021680012f810b40008107cd90004c0042d000269023680010223da4000978085a,0x18300fdc801a0f0cdc40003d83ef200009c1fe900341e19988000401fb6400b078feb200683c7f510000163fac80000d1fd640008e03ee20004041fe100007410ad00003a07de400000223f201d0401d52,0x2c1e403c80000b2a5e400007952f2000000a9790004060f3c80020d079c400d07900e200003de771000080a73c8000b507da40010c03db20018601f790000520ff880060807de40010303df20000501f79,0xd816102d00006b0856803405840b401a00c205a00d00c106d000014085680360583cf2000038a97900d81a0f3880161007d6400d0803ea20058387f5900341c3fa880006b07de4000002a1f200082c1e79,0x40c296d000006287e400103095b20000504b79080c300e2d00020e12b6400307096f20008501c7a0818300e4d000c0e12ee400105840b400080c205a000002076d00000303de800103041b4000050217a,0x26d3d0000016e3e4001031d1f2003078ef9a000428492d0002062db6800003273f2000818e4d900002872bc8002142b1e8001031e5b4000050f37a00040c537c80001429de40000594ef2000850305a,0x406743c80061e3bd680034a87ab400080c525a000002506c800003285e4000000f1b200082c4a59000000e2bc8002031296400106894b20018209b5a000c101ead000608295e40000594af2000034a571,0x287f2000005b6f9000002e77c800001733e400000a85f20000793dd9000016b9ad00000b525e4000009b0f400080c7c79]
def pd5 := pageBank extraWords 7 381 46 #[0xc0704e8801018a0045900450050134401018241469000022804b6400018a01369004061a011a4000182446690000c0911ba400018246f6900c12020b18406048082ce100000001c5a4000080c1269000060804da4000081812e9,0x40e111030803020082c510000e020b344010181c045200c08021ad4406020082cd10040c070124800018242c6900006091ada400030242ce900008090b34401018101242000020704b48000181c136200c100404d08010301012c2,0x40c0708a28000304419a9004060413128000081c4c9a0000026066e4010381422c20000a110678401020144cc2004060410108000081c40d2000060710588000008019f100c100410508010301040c20000c071068801038444c8a,0x5067c400008a024d9000061a0b1a400020682cd900406040d128000081c349a000061a175a400028682ce900408050d30a0302068140a8100a1a05208000186846690000a1a11ba4010181c224a00002110636400018441969,0x22e1936400038142cd200002050634800020482cd100002070934800020486bd10040c070f86801038143e5200c080a0b16400038282c9900406070506801018b81459000000106364000000c19790100a0a0b34401038141492,0x2050dba40000054376900010050dea4010201412c10002a0404d84000381413e1020080504f04000201437e100006070b168000081c8c5a000000c0b364000080c185a0000c070b2680000818189a00008320b364000081c649a,0x41a0404944000081c12d9000060704da4000681c137100c100404d240d04010135100002040db64000181037690001a040ddc4000001c37b900010040de64010301012c90340c0404d84000301c13a90000215049a4000a8201369,0x46206049a4010a01812690000214049a4010581812690040c092d1a4000017413690041a06049a4010312412c90000c5b04f84010306012c90000c2904f84000a0201369004060924124030402491490040c092432401018101249,0x294049e4000097812690040630049a40000824546900406180492400008a412d1000062904d84010182012690001009155a40101824366900c10090dca4000080c3669000020d0d9e4000182037290001a080dce401018181269,0x40e0501344000a81c057105410040154400008544259000023b049e4010186c046900c101b014a401030245669004060910924030402443490040c0910b2400008f41279000025f049a400009801269000026904ba400000056679,0x7410015440101870326900c101c0cca4000684033510000203139a40000b3c4e690001a270758400000404fc900000441c5a4010181c04590041a07011460d0301004510040c07012640d0301c0531000021410964010a8100451,0x4ba2a011a401018a404510000608595a4000080cb26900006082cda400009b404790000206319e40000004c6790000206179e4000097404790040c5b0134401030a404d1000000831de400000d85e790000038075a400000405f59,0x40e0509344000a81c257105410040954400008f4247900002bc091e400008a424d10041a0409144000081c24d90001a07095c40d0401025510000000825a40000004707900000011c1a400009b0047900002035a1a40000af80479,0x8a05065c4000801419d10000a420678400038145be10000205063c4000283102f10001605065c4000a81419710000605065c4000283101710000a2d06784010381438c20000a1c06784010301c0a920000a2c06784010a8102451,0x1a05065c4011e8100a5200408051f344010201418d1004620702948010581c0a5210c1607028c8010581c0a120048a0702948010a81c0a52004060702948001a01c0ad202c200702c48002181418f10040e05063440b038141931,0x21706364000185c19690040c070ba28000001478d900002151296401028384ad1004161002948000081c0ad20d016100294801058141e710000215079c4010c0141ed1000021503968010681c0a5200002050636400000541979,0x8614038e800008500e1a0048a060386801018180e1a0041a0603868001a0180e9a000281003c68010301c18990002807064e4000301c5ba900406071612800008b018d9000062c065a4010301c588a00406171f1a4010181c2e4a,0x22d0636400018b4196900406070e128000087018d9000061c065a400009b4085a00002143c16800008180e9a0000206383640000050e17900002140396801058180e1a00002060636400000501979004620603868010a0180e1a,0x20b06164000080c18d9000020306564000080c187900002030616400018310279000000c4ede400008341859000020c4016400001a019790000068065a4000034c18d9000060c4c564000083134d900000c9065e400003fc19f1,0x406070616400000d018d9000061006564000090818d90000642065a4000093818d9000007d065e4000081c5ad9000160716ce4000181c5b6900002310616400008c01899000025806364000003066d9000000019b6400002dc18d9,0x2071f26400009800e5a000026903a68000081d1ed2000025e03968001a02c0e1a000680303968010181c844a004164e0386800009f40e5a000020737b64000581cdf39000000719b64010581c1819000024506164002180c1879,0x40c1807a64000689c1f61000000044de400000011be9000000e44dc400002341de1000741007d44001d03c8071000000f44dc400002341fe1000026c0216801018107c59000000419b6401018101859000023d03868000097c0e5a,0xe1e36401018384a590040c0e12a64000080c0e5a000021408168001a050205a00000362a1e400001d41d6900000102a564000002d5079000007507da40000000eb69000010607d8400002d4806900406180796400008501e79,0x18793d59000020328164000002c785900000031e1640000034785900002064e3640000850e45900002143c9680000850a679000020628364000001878d900002141296400000013f79]
def pd6 := pageBank extraWords 6 111 46 #[0x40c1106224000089818990040a1106304010181c4042000022006344000188019610040c0710208000308019a100c0e020b14406038082c9100c08090b10400038242cd100406070490806020242cc10040c0704a0801018a01249,0x40e0504b04000a81c1361054100404d04010201436c10002a040dd8408020143781000060c0b16400038c82c990000e120b34403038282c1900002030616407028282c9100c081a0b12400038682c990100a1a0b30401018441849,0x26d049a4000097412690040c5b04b0401030a412c1004060704924010681c125100406040d9240106810365100c10040dc240d0401037118340c0404904010301c12890340c0704c84000085436690002a080dca4010a8101241,0xa0e1e344000085418590047a0702848340581c0a120000e0519b460b0381418110040e0516b040b038145b210042a0709144010681c245100000101c52400068404f418340c0701044010a81c0451000026c049a401018a41241,0x2d19b6401018b41849004061c061240000850e0590000214061640000000e379000026d03868001a0500e1a0000c0719a64010a01c1819000000738ce4010301c5a89000280716ca401018b0184900406170612400000547859,0x27d06164010581c5a19004060716924000097c1859000026006164000002c6659000025e061640001830665900006b70616400008313a59000000d1996400009a0185900002680612400871a01961001a603061640000b241859,0x50785900000014f964000183878590000c0e1e2640000040eb490000000475a400002381d61000008e07d8400009b00e1a004160737864000581c6619000060719964001a00c1859004064206124000013866d9]
def pd7 := pageBank extraWords 5 15 46 #[0x18b46649000000138964000a01c6619000020738864010a01c5a0902c0e05198460b038145a018340c0704804010a81c12410042a040d904150401037010040620061040103080188100c0e090b10406038242c81]
namespace Cpd7
def R := chunk book pd7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd7 i n := chunkSafe noNext ok
theorem c0 : R 0 8 0xc3b0802987610053080158400ad1311029a262205304d100a609a2014 = true := by decide +kernel
theorem c8 : R 8 7 0x64f8201400000327c130403d8200a0018600a = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cpd7
namespace Cpd6
def R := chunk book pd6 pd7 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd6 i n := chunkSafe Cpd7.safe ok
theorem c0 : R 0 8 0xc1b550040f60daa80007b06c270600706c1b0608d83002006cc0a30e0073fc4b12c401e60c00014c3800c4b23c4b10079846238201e = true := by decide +kernel
theorem c8 : R 8 8 0x355c440203da2681866880a355c474403d876338de1e01e240f345c44030081478362205b0ec670fc6c02c481e58880c = true := by decide +kernel
theorem c16 : R 16 8 0xc1b55029a2eb205345c440a6abb3014c1359029aceabb301ed98056ab88e8001828 = true := by decide +kernel
theorem c24 : R 24 8 0x30401b0ec30146c130cc1010e0802014b8600db8600805e6180370e015a280a = true := by decide +kernel
theorem c32 : R 32 8 0x130401b30401b826180381ec1007c130e051f04c300be1002814c200402982609826098300c02e098205a = true := by decide +kernel
theorem c40 : R 40 8 0xc23120298462405304c231203d826118901ec130e01b04c3b44c10236080360803828b8268805ee0986017 = true := by decide +kernel
theorem c48 : R 48 8 0x304c300603d826180530ec3b06c3b0e06588e1d8762382032c130c01c0f6098600c07b08c471203d826098260983625876098205a = true := by decide +kernel
theorem c56 : R 56 8 0x30ec3b0e03da2e2205319c3f3bc8f100658c61f9de47880329d540767604e0d888100ca30c01d18300e = true := by decide +kernel
theorem c64 : R 64 8 0x334501d9381805e2205032de80bc9f06c1819560803ab0601da2e2205355c470803d836098761d83032 = true := by decide +kernel
theorem c72 : R 72 8 0x33bc100ec9f3a065d93e0982022d17110298200ad000dc440f6e1003b19c3f27c43120658c61f93e2189032 = true := by decide +kernel
theorem c80 : R 80 8 0x311d140a6b388e0988828c1345c1b45c1345c102368188e0988e1c0cb04c1304c1b5ac9f0cc1306ceb0c0dd9d61205345c440a68b88814 = true := by decide +kernel
theorem c88 : R 88 8 0xd17110298360c050100a2b0ec100c68b93814d1711029a06098368183609a2046d172702993eb20701e = true := by decide +kernel
theorem c96 : R 96 8 0x30ec1304c131cc2306c1304c1304c1b041058ce1f93e2189032c10056609836778361d8201212b345d140c68b93814d17110299de8ba281e = true := by decide +kernel
theorem c104 : R 104 7 0x1836098761d83032c1b0ec3b04c1b060798761d8361daae0c0f30ec3b0e03d8761d8361d87032c3b04c130cc1304c1b040a187609826098460d8260d826198206e = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104)))))
end Cpd6
namespace Cpd5
def R := chunk book pd5 pd6 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd5 i n := chunkSafe Cpd6.safe ok
theorem c0 : R 0 8 0x309c100a66382609876080cb09c2b0bc5f07c1309c270ec2709c2709c2709c245061382014c2b08c2b08c2305c2305c230ac2306c3304c130cc2b05c2b05c106960d8360d836138460d8360d88e0d8360d836258360c2ab08c1304c4712065836118901e = true := by decide +kernel
theorem c8 : R 8 8 0x704c4b12c8f12c931008f88ef98360d890000f31101588e09bee2387623890018360c1930800311c23060658261188e0c0a304c477cc4b0ec1b0608d84e1585e2f84e1398e1d84e138360d84e1384896 = true := by decide +kernel
theorem c16 : R 16 8 0x304c3b5dc130406584e080101ec270bc1b090170901002c2709c2705c24416098260983007826098300b8367f8962583625836202ab0400c0101312c4b12c43230b5e09826259fe258964988052c1312cff5dc4b12c402360800805896478962588050 = true := by decide +kernel
theorem c24 : R 24 8 0xc1319c6f1bc6f10c8c2361385e1203e1384e0b8261384e1202e0a20b04c131cc1007c1b0401b05c1305c3b04d5404c30506080180f9ee258964788050d74056138200c01028c100101b12c8f12cab100a184e1585e2f84e1384e138761384e138480b84e1384e13848be = true := by decide +kernel
theorem c32 : R 32 8 0x304c1304c100cc1b19c1b1bc3f1ec1b18c1b1212d8201804e3387e1e05e378905acc1304c431bc3c0ac67120a9784e22050100b304c431bc630fc631208d820138ce1f8de1f8c624142704c430fc6c08c6712095866338de37956218d846 = true := by decide +kernel
theorem c40 : R 40 8 0x30402719c3f1b03f2ac40287e2204018d1319c6f0fc6312c3c23689826898ce1e076378961e16bb59c3359045826898ce1f8781b95620143709c4759045a263387e1f8c65587846 = true := by decide +kernel
theorem c48 : R 48 8 0x1a202387e3d98e4788046c3327c6f2cc3f12c3c2364f8f65991e1f8783cc3b0ec2b0ec5f0ec3b0ac1b0ec470ec244161d8b814c134403319c6f0f04323c402d689888218301e0701a05850861388e0dac81582041 = true := by decide +kernel
theorem c56 : R 56 8 0x33ac271103d8260c0530ec3b0ac3b17c3b0ec3b0ac1b0e04f11c3b0912d82026090220a306d0013c6f1ecc710c4828681a202587e598863789050cc704c330c051870238b81e = true := by decide +kernel
theorem c64 : R 64 8 0x61d8c82d876120983cc1816c1b09c1306c1b04c1b04c1b5a05012c1706c18556800b61f9661f8962011b11df711c47310541e609826098260dad619826180ae098364f8660983675860b4ae1388e0d8602dc3b0b0530ec2411079a202987e5991e1f88046 = true := by decide +kernel
theorem c72 : R 72 8 0x305c100a60db36320a6740be3388050d5711ceb25cb323037100a184e1385e120be1382e0b84e1384e0a1e30405f3dc8f23cab1008c00319c3f25c3f12c401e63387e4b9ee1f8803c = true := by decide +kernel
theorem c80 : R 80 8 0x60daae320b0338c80f88050c670fd271bcf7100798360d8f833836138364f8360b8260d9d6278360d830aad171106749cb010c4b100a1836ab8c83193e320362014345c4727c972703f12c402861a0c60807b187e4f8de4788037 = true := by decide +kernel
theorem c88 : R 88 8 0x116100e01ac1022c1304c1304c1021c1304c201bc13041190e100d01ac1b06c1b06c13060830907f0407306c1b06c184b60d8260c1060d8360d836120f03a0de0d8308cfe0c0f609836080dfb8203406780de0c0d023 = true := by decide +kernel
theorem c96 : R 96 8 0x2806f0609b0605d8660d8361d836098460d8305a9c26c101a0498304b83608126ee0f25c1b0608c124983047836080bb06c1b06c1b09c230608b06c1b06c1820c1b0612d84609820420e832 = true := by decide +kernel
theorem c104 : R 104 8 0x18360d8260d8360d84e09830401505012e0d83096c1b0e0ac2ac1824c1343c181f0c982057836098703d87609826878260c1e2ac181ec1823c101c61c0ee0813eee0cbb8204c067060a428c1b43c181c08d48378704fa182e = true := by decide +kernel
theorem c112 : R 112 8 0x2dc1b0cc481260d8462416028b306c3312049846098262389032c1b06c1b06c270cc1b06c4706c1b06c1b06c1b121418660d88e240a306c331203d8360d836098360d84e3f836098304015853836098360dbb60d830d2 = true := by decide +kernel
theorem c120 : R 120 8 0xbf08c480d6118360d896240cb06c1b06c1b09c2306c1b06c4712c1b06c1b12c1b0615583611846240a30a0bb1203d76098660b846098261983609896098207ec1b08c1825051836101681e = true := by decide +kernel
theorem c128 : R 128 8 0xc1708c1711c331207988e0d876238362583046c4706c471205188e1188e2388e221162388e098885383082c2022c13080a3060798462388e2388843826181385a87040980d60d8460d8360d8903c = true := by decide +kernel
theorem c136 : R 136 8 0x3090bb08c23120658306384e0d8360d88e0d8360d836258360c23306c2306c1b06c481e6158461384e1388e1017613866138661584e138961384e13830c8c1b06c1b06c1b09c2306c1b11c4b06c1b060c306c185560d836098360d836138260c18625820598360d830a0c1b04c1830c1b06c1b09c4b04c1306c1b061198460d8362389032 = true := by decide +kernel
theorem c144 : R 144 8 0xc1b06c1b06c2714c1b06c3b06c1b06c1b06c1b121418260d876240a306c131203d8485f88e1189032c1b05c182fc1b09c2306c1b06c4706c1b06c1b12c1b061698360d836138360d836238360d8360d8960d83096c1b08c471205184609826138461184e1384e138461185082 = true := by decide +kernel
theorem c152 : R 152 8 0xc1832c3f04c181f0798606583619836098203c143040740a60d8360d8360d8360d8360816b090bb09c4708c481e64d87609846258760d83050c9b0ec1308c4b0e0798205d8901e = true := by decide +kernel
theorem c160 : R 160 8 0xc2308c3b04c2b08c1305c2304c1304c2b06c1304c1b041698306587e098360d836241585ac3b04c3b0ec1304c3b14c3832c3b040cf0ec130cc13040a85f60d8360c1984a0cb060cf0fc1306c482408d9e0d8304609306c1b06c1b06c1b06c1b040b58360d8260d836121960d8360d8260d8360c10096 = true := by decide +kernel
theorem c168 : R 168 8 0xc3b04c1304c3b04c13040a188e0d876220a311c440a61d84609826098261d83609826081a078c1b06c1b06c1b06c1b11c1b06c183760d8360d8360d836238360d83064c3b04c1304c1308c1b11c1034c103761d82609876081a61d8361d87064 = true := by decide +kernel
theorem c176 : R 176 8 0x304c1b11c201460d84e25876ee1703cc1b06c13120b41960d83609890580cb05c200a609846118360d826118461016b04c1708c1308c3309c130cc170ec1035c1305c3050609826098260d836081ae0982064 = true := by decide +kernel
theorem c184 : R 184 8 0xc1304c1b09c2312c3b770b82d60d836098360d84e25bc609836098360d8306025b08c1304c47120658360d8360d84e118360dbc6238360d8360d8960d830aac2304c1311c481960d84e25876ee1783cc2706c47080518ae1384e138362384e1384e1384e138460d83096 = true := by decide +kernel
theorem c192 : R 192 8 0xdb06c1b040498200ac2b08c2b08c2305c2305c230ac2306c3304c230cc2b05c2b05c1069613826118261388e13846138661584e0d84e1425b08c2309c2304c2308c2b08c2311c4704c1b0cc330ac130ac7f09c186e60d84e25876ee1883cc1b06c1b09c2306c1b11c1b06c1306c53061198361384e0d85625876ef8885a = true := by decide +kernel
theorem c200 : R 200 8 0xc1837c3f04c181f079be0d836080f02ec101d0298264605304c2717c8c1460d836098360d8361391ef1826098260d8308cc1b06c1306c1b06c1b090db06c1b04c1306c184b60c1b609826098303c = true := by decide +kernel
theorem c208 : R 208 8 0xceb09c47060519d61788e2387032ceb09cef080518263387e1f9d64788046ceb09c440f6098ce1f87e4f91e2011b11c440a60d836098360d8486f8360d826098360c1008c = true := by decide +kernel
theorem c216 : R 216 8 0x38dc271103d9d6139de0b82032c4711029c8718360809344c440a61d85ecd9d6120cb3ac2709c441467584e2383028 = true := by decide +kernel
theorem c224 : R 224 8 0xc1319c970fe3723c40236098ce8587e741be2011b04c670fc3f3ac8f1008de63187e1f9d64788042f310c3f18cef23c402167584f0207b3a0ec3ae370fc1b110e4287021d61384e7788e0c1c050 = true := by decide +kernel
theorem c232 : R 232 8 0x382c271103dee3387e1f8c64788042c2706c180f6df88e13876238303cf719c3f0fceb23c40216098ce1f87e7591e2011bcca30fe0719c8f100858207982609826098260d8ce0d878759de0d91e0d880aa = true := by decide +kernel
theorem c240 : R 240 8 0xf318c3f0fc6323c402161388e1388828c1b06c2711c1b09c4706c1b0ec1b060f1a262388e220a304c6742c3c3ec403208d8263392e1fc106d88046dbf110fb82c4711079f61388e0d8202e = true := by decide +kernel
theorem c248 : R 248 8 0x1a262220e0993e09830468384e238360c0bf04c670fc6f27c4b1008d84e2f836122061384e178260db787f8262f84e13848aac1b06c1040c1b04c3b0ec3b04c1b060f1fe1d8761c09304c630fc3f18c8f1008d8263387e1f9d64788046 = true := by decide +kernel
theorem c256 : R 256 8 0xde846c2445c9f11c18430a11043c180de098ce1f878858862411b40c4442c1327c1311c382842c2711c1b0c05f8263387e1f93e2189046dfb06029826338de1e20e2588046 = true := by decide +kernel
theorem c264 : R 264 8 0x12328c3f7ac6710c4821e08246098260982609836338361e2364f83621836242ab04c6725c3f3bc431208d8263387e1f93e2189046c1319c970fc9f100cc2348c630fc3f27c43120872310c3f18c9f10c4821e4e2388d9de1f8362222050 = true := by decide +kernel
theorem c272 : R 272 8 0x9982011998261806f04c670fc3c4bc431208d8263387e1f9de2189046d004bcef06c44194bc244ac470c05f2719c3f0fc9f10c4821e3387e1f93e218903c = true := by decide +kernel
theorem c280 : R 280 8 0x60827e778209d88e4f9d0509d84e4f8262782039c1319c6f0f13710c48236818889b826239d61c11a6e1388e0d8602f938ce1f87e318862410f04c670fc3c4cc431208d8263387e1f93e2189046 = true := by decide +kernel
theorem c288 : R 288 8 0xc1b0dc1b09e0f06c9f06c1704c1306c333a1530614f13c1b06c306954c2f11c1311c1b0ec4f050af86609820a78260d8b6118260993e198260d8be0d850a58360b82e1837304c1304c1b5ac3304c3051c1306c9f0cc1306ceb0c155ac8a38701ed670e14327e081950c2711c1b0c05fc16138881e = true := by decide +kernel
theorem c296 : R 296 8 0xc1304c1304c13061684bc1304c1b1cc473bc1b0cc1306ceb0c191a2e238881ed1711c1b11051a0623a9e0c0a2ce2385ecc2c6b5888979387c2b09b93e238361c20e742760c3170ee1b5915f090655b86c4713c13110738260982609830ab866098607d8364f826198260dc1619860be = true := by decide +kernel
theorem c304 : R 304 8 0x5ec2b0910f040e01ce182e8878661d8360982050c1304c1306d6b04c133b17304c1b27c3304c1b3ac30556098260d86609866238260d88e198362220b40c445bc9f3a0658360d9d8b18360d84f078261393e0d8361384e75ac89f8360c32304c105ac1b45d6b06c1055c1b83c1340d035ac1b04c1b04d136fd5759e9b06c188261982619820af8260d8264f86609836098260dad675860b4 = true := by decide +kernel
theorem c312 : R 312 8 0x6218c4617f0fc186117426e098260982609836b5826099d8c58260d93e098260d9d6182fb161393e0d8202fc1340c4461c1311c470e0a18709c4706c3017e0cec5fc9c12dfc2711c1b0c05f870bd870bb830881c846 = true := by decide +kernel
theorem c320 : R 320 8 0x182633878cb9de2189046c1319d270f17f10c482365c13040379704023826083260982609ad0c78260c23e09836803060d8261d8207632304c1304c133bc1304c1864c3846c1304c1b1cc473bc1b0c0eb0617b04c1078609826098260dad619826182fe098260d9de198260dc6e182fb1613bd60d8602f = true := by decide +kernel
theorem c328 : R 328 8 0x304c1304c1306c1306c1306c1304c1b06c10466098ce1f878b78862411b04c670fc3f27c431208d8263387e1f9d64788046cd8ce1f878b38862410f0ec3b0e1230e0f304c6304c3f04cef10c6f04c485048c630fc3c62c4312087826338de1e30e2189046 = true := by decide +kernel
theorem c336 : R 336 8 0x304c1706c1708c1304c1304c2317c1b08c2b05c1b06c106717d87609826398260982611836098260983608233363387e1f8c62189043df706c180f60982609b7e0983609826dfa060983609b788cdbf11df442c18196098761d8b8938207b826338261f8267788637826242aa4e3387e1e2e62189043 = true := by decide +kernel
theorem c344 : R 344 8 0xd0311c4711051876098263982609826098460d826098261d82096c1305c2308c1308c330ac2305c2b05c1b06c1069c4f08c205f61d8260982609866098360816b04c1708c1308c1304c2305c2b04c7305c1b06c1068c230817d8760982609826098460d83609866081e30ec1304c1304c730ec1304c1304c103c60d8260d82e0982e098361d83064 = true := by decide +kernel
theorem c352 : R 352 8 0xc1304c1304c1b06c106ac13040c9826138260d82609836158485ac1305c1b05c230cc2704c3305c2b04c1b08c1304c1706c130419185611856118460b8460b846158460d86609826198560b8560b820d2c2308c2b08c2305c2305c1708c2308c1b0cc1308c330cc1304c530ac17051e18260984e0d83e0b83e0b83e1b83e0986e098560f82e3983e0f83e0a37340c4711d4f11c1306c182861388e1388e0d8883c = true := by decide +kernel
theorem c360 : R 360 8 0xc1b06c7c6cc1306c5305c1306c53091af04c1b14c243fd130ac1b06c1b13c307d60c3661d8760d8770983050d78761d87025c1319c3f0f05710c48236098c61f87e318862411a463187e1f8c62189043c1308c2306c1b04c2308c202d60982e1182611866138261982e1d820d58260b860a0 = true := by decide +kernel
theorem c368 : R 368 8 0x306c130403d8360d8260d836098a60d8760d8306ec1318c3f0fc6310c482362384e0d88828c1b04c180f6098361c3761d8761d8260b836098261d870d7826882ab06c1b041bb06c1b041b70ec3b0ec1306c184660d848db876138761d8261984e0b84878 = true := by decide +kernel
theorem c376 : R 376 5 0x69784e0c07b06c3706c1b06c2778c1b06c1b06c1b06c1846613830dd82e098a60b82e098761d8363f826098261384e098260b828dcc3b061bb09c1840c1316c1b0ed6b0e1b306c1306c2755c2704c2b09c28736098262984e0c2060b82e098761d83629826098261384e098260b828dc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))) (appendSafe (cs c216) (appendSafe (cs c224) (cs c232)))) (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))))) (appendSafe (appendSafe (appendSafe (cs c288) (appendSafe (cs c296) (cs c304))) (appendSafe (cs c312) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (cs c360) (appendSafe (cs c368) (cs c376)))))))
end Cpd5
namespace Cpd4
def R := chunk book pd4 pd5 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd4 i n := chunkSafe Cpd5.safe ok
theorem c0 : R 0 8 0xc3705c1304c5b07c1707c1705c2307c1705c2304c1309c1b07c1705c2307c1705c2307c3707c1704c2b0dc5f0dc2b07c1705c7307c1707c14e16239860b82e1982e198961da38021bb09c470ec1304c1b09c2312c3b470003c61184615846158461182e1182e11856118460b8460b8661982e098e6158460d86609826198560b8560b82154c270ac2309c2709c2b0bc2b08c1b0900b09c2711c2000c270ac2708c2b09c2712c2709c2709259826098260984e0c0160b8260b8e609826098e60b8260b8660b8d60982e398263984803836198260b8e60984e0982e138960b8e6386930800705c2305c4708c4828609826098e609836098660b84609826198360989609820b4 = true := by decide +kernel
theorem c8 : R 8 8 0xc5f0ac3b0ac3b0ec130ec3b04c5f04c2f17c3709c3b0ac1b0ec1311c38041e185e09916298be138580b9161785e1d8b80985e0985e2f8261785e1785e1b826098261785922c1b06c1b06c2708c170ac1b11c1b06c1b06c2405c273fc4b12c2736c274ac240220984609826238967f9b6259b6940086ec1b0801312c8f12cdb2a0002d61b826098262d83e0b83e0b83e0b8260983e0d8360b8460f8261183e1b83e0986e1b83e0f82e0f83e0b8280782e118417cc2709c1b09c1b09c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c24022d182609846098460d8261182e118260f82e11826098460b8460983e2784619876098260d8360d83136 = true := by decide +kernel
theorem c16 : R 16 8 0xc2706c2731c2709c2c08c1b09c5706c2b0bc5f09c2705c1309cc70ec2406c1b09c5715c2709d7709c2709c1705c271cc24c366203e13826bb8203ccc70401b05c3b04c1706c142d6cb876098262582655a66158260984878c2709c2708c2709c2717c2f17c1b09c2709c1306c2709c8f17c2b09c2709c2709c248760982e0b82e119183cc2b08c2b08c2305c2305c230ac2306c3305c130cc2b04c2b05c1705c4b14c4b16c9305cab0500c9b61d856158ee1585ebd85609856158ee158763b8561d85e138261d8ee3b8262d85e3b8ae1585e1602e098ee0985968 = true := by decide +kernel
theorem c24 : R 24 8 0xc1305c1b05c2306c2304c2304c1b05c3308c3305c2b04c1b08c1306c1706c13042098461184611856118460b8460b82e11856118460b8460b8661982e1582e118460b866098461982e09826298560b82972c2f0bc2b0bc2b0bc8b5ec2b31c2f0bc270bc271dc2f04c2f09c270bc2f12c2f0bc2f0b0230bc770bc10a56178760986e1385e2f8900e16b31c3b4cc173001b05c2709c143261384617836138ae1185e4984613836138ae438560b8260b8561384ebb82e0a3eb09c1308c9311d741e617826458a62f84e160461798e1d8b80f85e098261784e1385e1786e0985e1785904 = true := by decide +kernel
theorem c32 : R 32 8 0x311c3b0bc4704c3b11c440dc270ad2b09105b86e2382e1582036c47040330bc470ec234fc4704c480bc1315c27091418360c0660d82e098360d83643836138a60d8360d84f5782623a7e0d84e3f8360d8ae4383625848158360d8360b8361982e0b83638692f0dc200ac470ac2b05c242a60804e238762587613856098ae95980789c1b0cc1b0cc1b06c1709c1706c3306c3306c274bc3305c1706c3306c3306c4b0ec1306c171cc1b06c1b05c30b160d8360d8ae138360f84e0f82e0d8361784e2b8362b836098360984e0f84e0f83e0f83918 = true := by decide +kernel
theorem c40 : R 40 8 0xc1b06c1b06c1306c1307c1706c1b0bc2706c5715c1306c3306c5715c1306c3306c1304c130dc1309c1b09c2709c2707c1305c1f06c1707c1305c1f06c14f560d8360d836098360983e0b8360d85e138362b8ae09836198362b8ae0983619836098260986e0984e1384e1384e1383e0982e0f8360b83e0982e0f8360a7ab06c1b06c1b04c1f05c1b06c2f09c5704c1b08c1b15c5704c1b08c1304c3704c2709c2b09c2704c1307c1305c1f07c1305c1f06c14d261b82e098262d83e0b83e0b82e1183e0b82e118260984e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b83e0b83e0b83e0a70b0dc1704c1316c1f05c1f05c1f05c1708c1304c2706c1f05c2307c1705c2307c3707c130dc5f0dc2b07c1f05c1f05c1f05c1f13c4cd26198661986619856098361985609866198560d90e0d82e19866098be2d8660d82609866098260d8ae1982615836198617cc1304c1304c2304c2304c100ec3308c1308c1306c5308c1304c1308c1308c330ec131fc1305c530ed1c0dcc00b2d1d86e239860b84e138268e0505e = true := by decide +kernel
theorem c48 : R 48 8 0x60d836098360d84e0983028098218360d8482b84e258962584e2584e2184e463eb06c130605306c1b0904811c1b06c2712c273fc4b12c2712c275dc27101cd3c181203f04c4b12c4b12c9310c8c39c704c4b12d7712c4b10c8c2ac30603f12c4b23c4b12d77100bf8360d8360f8260d8361784e138260d8662b8260d8a61b826138560d8a60f84e098260d8262783e0f826278315ec470ed337fc4711c470ec470ec4b0403b3003009c2709c27091918260b826098b61582e0f82e0f82e09826158360d8b61582e098460b8361b86e1b83e0983e0f83e1582e0ba560f89e0f82986 = true := by decide +kernel
theorem c56 : R 56 8 0x670603f12c4b23c4b24cab100bf85e0985617856179161785e0984e1785e098261785e1785e1785e1b85e1785e164130ec1705c1b0506585e09916298be138583185e1785e1d8b82d85e0985e2f826178582b85e1785e1786e0985e1785e1650306c1b06c1b09c2306c1b06c4706c1b06c1814c1b06c2418c273f0332cc2731c2710c2712245846098262208e519f82fa7e63886241e30405f0ec135dc4f05c142860d840200b64bb1e9f98e2189064 = true := by decide +kernel
theorem c64 : R 64 8 0xc3b04c130ec1304c4b04c4b04c4b04c9306cab04c40556098262d8260986e120f61b86e0986e098b6080ee098583586e0986e0985e0986e0b82e1b8262d85e160ae1b85e1b86e0a61b06c1b04c1b0907306c1b04c1b06c1814c241ec273dc4b12c2712c2723c27101f5876098761d826098762987039820338260809e080ee09896098960989647956098810ec301cc1b0cc130404b12cf712c4b24c8f10119820238967a0de25896478805ac1306c101bc1b04c1306c3304c1305c135dc170c1418360c0c8200d62591e25896558806e = true := by decide +kernel
theorem c72 : R 72 8 0x60d8360d86e0d84e098303f826138ce138de378de138c61388613918dcfe0d826378de378de338864617f04c6f1bc631bc6310c8c28615846158461182e1182e118561183619826098661582e1582e0982e518a69f8b63382e3782e244db0bc2f0ac2f0ac2f22d7b0ac2f0bc2f0bc270bc271dc2f0b07b04c2f16c2f0bc2f0bc2f74c2f0bc2f0b06304c2f04c2cbe61da6037826600be0d82e0b89e0a1bb0bc3b04c370dc270bc5c1ac13400583c61d8261b91e0982661b1e2f84e1382078 = true := by decide +kernel
theorem c80 : R 80 8 0x306c130609f06c1b0609423c2710c271bc3f1ec2718c2719c27121a5360c128438262187e1e126338de241d23c1310c3f18c3f18c6f120ad160c10e2187e3787e318ce2418311c1306c4704c1b1bc1b1bc1b1bc3b18c1b2ac1b1015588e0988e238261988e1988e23876181060c0fe1d8ce1d8de1d8de1d8de23956218810ec1820c671bc6f18cab10c6c2d41836098de378de33956218d860 = true := by decide +kernel
theorem c88 : R 88 8 0xc1b06c3706c1b090a828c1b06c1b06c2719c270fc3f1ec2718c272ac27101e1560da06098861f878538ce558806ac1310c3f18c3f18cab100a146818861f87e318ce5587856c1b06c1b06c1b13c1b06c1b06c1b0609f06c2718c271bc3f1ec2718c274ac24022098260811e218de3187e31a50021930608b18c3f1bc3f18ca8000b58360d8361b836098304f8304c1160d836138ce1387e1f8f6138c6138de13890fa = true := by decide +kernel
theorem c96 : R 96 8 0xc70bc4430c1b070b82b0a705c4c24c4f0511182047886378c61f8c6478805ac1b060bc22c670fc6f0fc632ac40375f830438861f8d85d8ce5588060b7060b028c670fc3f18c6f12c3c355ba06098863787e318ce2587860b340c1b04d0310c3c2bc671bc4b0f0e9870518c61f87e31956558785a = true := by decide +kernel
theorem c104 : R 104 8 0x311c1322c9f04c1311c470bc13040cf0b10587609876298be1d870698761d8ee158561d86e1d89e0988e1d85e0986e08198fac3b0ec3b31c3b040d311c3b0ec2308c2b0ec5f0ec1b0cc3b0ec2b06c3b11c3b08c134dc270ec1b06c44a566219e1da6e2f8303cc3b0ec3b0ec3b13c3b0e0b706c1318c131bc130fc1318d9712c3b0f1b98360d86e0d8360b8506416e0d8360c13e138ce138de1f8f6138c61391e13880fac1832c102f0b02a09b19c3f0f0c7230f18206583609a06098204b88637878618ce4788096 = true := by decide +kernel
theorem c112 : R 112 8 0xc3b19c9727d8310c9b100a1836338ce49926f78ce201430bc2f0bc3722c370ad830bc2f0dc270bc3704c2709c2f0bc2f0bc2f0bc2f0dc34826c18260b82e278283cc270bc1b09c270bdef09c1b09c5705c5705c2b09c2705c145f609826198260d8260d826198261982609836fd836098661982623826098364f8671f8261d826638760984e09826098f97cc130cc130cc1304c1b86c2b0cc1304c9f04c330cc1311c1306c330ec1304c1b16c3b66c130ec1034c130bc13042d188e0985e098262388e4f8260998e1384882 = true := by decide +kernel
theorem c120 : R 120 8 0xd71ec7b2ccb323c3f0f0998761d8761d8361d8568982693826318264f8262198e258762032304c1304c1b04c1304c1304c1706c1706c130cc1306c338fc3b04c3b05c2704c1704c508c6098260986e0d86e1582609866158661d8261b826cd8760986e1786e1a39b0ec3b06c3b0ec3b0ec3b97c1b04c6704d2704c9f04c4331c4b0ec406e61183611836338ce4992633926201bb06c6719d3724c6724c402861d92e3193ec18864d88050 = true := by decide +kernel
theorem c128 : R 128 8 0xc4711c3711df311c4711c4436c3b27c3b1ec472cc471ec4712c3f101b9876118761d8761d8272d88f2f8760993e098f60993e098f6598961d880e6c4711c3711c470ec2306c4435c3b27c3b1ec472cc4723c471ec3f101b98762393e3d93eaf8f6598805ac3b0ec230ec230ec2b040db0ec4704c9f04c6f04cb304c3f2cc4b0ec3c736181b06b93e3d9661f8de2587864db0cc1b06c7b1bcb32cc3f12c3c3561c1ae1193e3d966c787e5987864 = true := by decide +kernel
theorem c136 : R 136 8 0x30a0ec3a0dc3cc3f1ecc710c6f120ddde15a0609946378f073a6e218906aeb40d0328c3f2cc9310c6f120c198e081ce0d82e0b82e94143110df080e30fc7b31d8f10d28326fa065187e3da569b91e2015b06c1b08c2b09c1b0cc2306c2309c3304c2706c2b0ac5f0cc2b06c186e619866198561983619826198361982619826098ae2b826158560d866158f6399262d87e2b9662987940 = true := by decide +kernel
theorem c144 : R 144 8 0x10306d0328c3f2cc9323c3f100c38365187e1f93e4787e201433ac470bc9f11c4709d283f0b588e0d8c61f8f6201f6200685ac4704c2f11c4711c130ec8c3ed8f09c2704119f61b8261382e140e30ec130ec5317c3b0e0f70ec3b0ec770ac2b0ec3b0dc103cc470ec2f04c37040e30e21d88e2388e23836238462388e0d860778361c1ee1d8de1d8f61d98e1d88013890fa = true := by decide +kernel
theorem c152 : R 152 8 0x1b7e0d9461f87e4f87e258805ac470cc9f0fc7b27c3f12c402d60d8360d8360d836098360d836422260d82e1382e0988e4f8ae0d8362b90e0d9d61398e0d8360b82e0b8360c219688988eff93e2388e0d84e0c1ce2621075c3304c1043c1306c5b08c3304c3042c1313c1b13c2304c1327c3304c1b17c1b0a0ff05c1705c309b62388e0d88e2388e238360d88e0dbe61d8c61d87e1d8f61d8861d8801d890f0c3b04c8b0ec1304c3b0e10718c13040e30b11988e12206238306e20e1f9d6478786e = true := by decide +kernel
theorem c160 : R 160 8 0x308c230ac2308c1708c1708c2b08c1b0cc1708c230cc2b05c2b05c1705ca314c7b16c9305c3f05d28a060d8360d836098360983e0b8360d85e138362b8ae09836198362b8ae0983619836098260986e0984e1384e1384e1383e0982e0f8360b83e0982e0f8360a7ab0dc1704c1316c1f05c1f05c1708c1f05c1708c1304c2706c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f053858260d8260b856098360d9460d87e0d926138de0d89609880bec1b06c1b1f11f06c3709c3704c1b06c1846c1b0ec9f0ac1b04c1b06c1306c5b061070b0f30dc3706c37062a988efa22e238307623e1e2261f8906ec1304c130dc130411704c1b04c3304c30400eb04c1846c1b0fc1b2cc3f1bc1b12c13102318408b8460d836819461f9664987e2588082 = true := by decide +kernel
theorem c168 : R 168 8 0xc4725c6328c4364c43280a1826098261b820938260b876098709187609836338361f8364b87e37836258262041304c1849c670fc3f31c3f12c403249c970fc9719c3f12c4026e1382e12246138361582e1384e178ce1f8f617936179ee1787e13880dc9182e4b87e4b8ce7b87e2015f05c970fc3f26cf70fc4028609826098a6098260daf615826098262982609826298261d826098208f8261d8263187609a2e09876081ee0985e098217c = true := by decide +kernel
theorem c176 : R 176 8 0x304c8f3d12b23c8f2ac402860d826098760d8364b836518363184e3783625826202ab09c4f05c1709d0b28ca319c4312c403c60ba1631946318862588050c2725d9328c6710c4b100a188e2388e2b88e0b88eb387685876318765187621876219462432309c1709c9728ca319c8f10c403260b92e319463191e2188050 = true := by decide +kernel
theorem c184 : R 184 8 0x9b84e239464b966499185388061c630fc3f1812b18c402360d86e0d8360d8360d83611836138ce13936759661391e138c613880dcc6326c6327c8f18c402361785e1786e4586e1585e1785e1786e1385e162661b8261785e1785e1785e1785e1786e0848b0412b06c1713c141e60d836098360d84897836098260d83612266139ee4791e1391e1395613880f0978360991e7b91e47bde5588061 = true := by decide +kernel
theorem c192 : R 192 8 0xc1050c1851c3f1e13f1bc8f100c94364c3f27d371bc8f1009b8361b8360d8360d8360d8360d8360d84e3384e7a2265984e3184e2584e203c318cf718c9f18c4b1008d836098ce6227e4f8c6258805a9f86e0d8362782039c2709c270913b09c2b05c2705c2f1910727c2f19c2c4cc2f19c27101b98209c240802689615046 = true := by decide +kernel
theorem c200 : R 200 8 0x31315b05c1704d0b0fd2719c6f3dc403c609826098260dad619826182a609830a5866098309b8660c2ae0d92e0d960638de0d896098812ca984e238361994693966481862588075c177dd0b0fc3f3dc6f3dc402d63187e1f8c6300de2011b09c1053c6451c9f19c641ac403260829892280a41783211a96239464b93e481762588057 = true := by decide +kernel
theorem c208 : R 208 8 0xc2706c245cc2706c245bc2c5a1670616305c2709c1709c245f6098260986e0d86e15826098260985609820a386e098262987609a2e1d8261b85e1b82118c1304c130cc1b06c1306c9706c3f06c9309c6f06c4b04c405f60d88e098662383631836498364988e3183649826202ab09c270915f09c2709c2709c170bc6447c9f0bc670bc670b07b09c406e61382e122b613bc61384e138562b84e178ce1f8f6179ee178de179ee13880f0c1304c730415f04c1053c1304c130ec135513b04c1b19c1846c1855c6719c181dc1310231820ae2b08a2a0640e046 = true := by decide +kernel
theorem c216 : R 216 8 0x1828dd84e0b870da360cc3160d82e8d8460982e122d0aac386b1ab05197471642369c286819c6619746c230ac28580d7930918f0ac1862d1c21e1384e1384e0d848c385e1384e0c2fe1384e13848b984e1384613848dcc1304c1304c270618705c1305c7304c1304c7309c1305c7305c6b091830617b04c171cc1309c1305c245bc171cc70b960c170517459c201ce0c2fe0d83609830bd8360c2ee158260d826102c60b8260d828c8 = true := by decide +kernel
theorem c224 : R 224 8 0x3a6098261188e240e709c2b08c2709c270ac2f0ac2306c2473c2711c23091c709c2709c2709c4b09c248260d848e784e0984e3984e138ae178660b82613848e588e138261384e158261384e1382e1384e244db081cb08c1311c481e71c1309c331205f84e138560d84e1383613856178560d836123861383612378dc34e0c326138361384e8784e1384e13848b855309c1306c2470c2706c2704c1309c2f0ac2706c245b1b7041ac68c2706c2709d0f09c1709c24966138361237e138260b84e17836122d8d8350ce31e1384e0b830c8 = true := by decide +kernel
theorem c232 : R 232 8 0x3fe0da8e4d830fc3e8f83d8f23c62384e118960c3b623a8e2438e24326259866040704c107ec130cc1b08c1304c2704c3305c3304c1306c4b04c3306c1312c13041f5826098260984e0c3ee0b8260b8e60984e0982e19828078260b8e6098e6123a60d8660983625826138260b84e2582e398e186f982609826398660d846098261982e11826098660d826258260833fde0d8360f82e09830f58360b836138260d8960d836082c7ce09826098e6098260d8460982e39826098260d820c782608317c60984e09850ee0e7b60984e09856243a843 = true := by decide +kernel
theorem c240 : R 240 8 0x311c3308c2311c4711c2b08c4708c471121083c4711c4711c1b0ac4708c2869c5711c2708c270817ca0619866198661188e224260d8660d8261986619836098361986619836082f62388905836398262388e0c3460d8e6085cb0420f05c2306c1306c1708c1b08c130617881c1306c1b05c730ac2867c1706c171cc1b05c2306c18a061988e2388e238890440e0d82e15830cb888ba25b09c4480c2709c2309c4711c4b300dd82608406098260982639826098660d84609826138261982e198260982e3982619836098960982136c270adc40f60982609826258361189050 = true := by decide +kernel
theorem c248 : R 248 8 0xc1f05c1f11c231221c23611826098260988e2411b11c170cc1704c1711c4712cc032609836d44462582609a88e98890f846603062382e398266d82e398260d8362242905890e5890d78966198154c4460c1708c1481c206a0a188e1243611a8e0988e13896138486ec1886c1b04c1704c1b06c1b09c8704c1b04c1b1cc1b0621704c1b06c131fc4704c2709c4b06c1b06c171cc10af62242e11826238903c = true := by decide +kernel
theorem c256 : R 256 8 0xc188ec188dc1b09c1b09c9b06d47061f709c1b09c848cc6b06c274bc1861c248b2208621306c2712c1b091cf09c2709c4870c4b09d2f4b37186e0b85e124660f82e0b8460f82e0f82e0b8590f84e4382e1184e0c3d60f82e0b85e1986e1583e1b83e178960f82e0b83e0b82e3869309c2b08c2709c2709c2f15c1b091870920f081e709c2b09c230ac27091bf09c2709c248c6138561184e1384e1385617856118361245e1388e103b625856138461384e138491584e1384e124db06c248bc2704c271cc2709c1704c271cc570bc2b09c2706c1b11c4b09c2704c1709c2489c270926d84e0d8491584e1385e0d849138960d830eb84e1384e0b84e0a3230822309c2309c4708c48286223a60b8460d88e1189050 = true := by decide +kernel
theorem c264 : R 264 8 0xc2709c2309c2709c270b24308c1b091f709c2709c47081f312c2b09c2308c2709c4b09c2709c249b61b836178492183e0b83e0b83e0b85e238ae0d8460f8361184e0b85e1b83e1b83e1783e0f82e0a01e0f82e1183e0f8297cc770ac2f0bc2f0bc470a23c7bc2f08c2f0ac230bc2f12c2f0bc2f0b23309c2f0b2091f846118360d83e0b84609830f58360b83613846118260d846118960d8360d83102c1b06c1b06c1b06c2708c1b06c2706c2706c3709c1b09c1b06c4706c1b06c1b12c1b0623184e13836138361384e2b85e2b8361384e1388e0d8490184e2b84e438ae1384e1384e2584e1384e13a5e1255306c2709c2705c1315c2f0ac2709dab09c1311c2709c2704c1709c2771c27091f5836098e6098260d82e098360b8e6098360d84e0d8361384e0d836138960d8360d84e118360d836238360d8360d8960d83186 = true := by decide +kernel
theorem c272 : R 272 8 0x26306c1b07c1706c1704c187ac1b09c1b04c4b06c1b04c105e6138260984e1384e2f85e2f8260d8492f84e1d8212b84e1384e1384e1384e1389104c1b0925f09c2704c271cc270ac2f17c2709c170425b0ec2709c1315c2709c2709c27122318212d8561d8903295c1309c13120618561184e124a61585e158460d8492784e1388e103fe13856138461584e138961384e1384922c270823708d4709c2708c2306c2708c48416138461384e17836124961384e2248e1384e1584e138961384e13848dc = true := by decide +kernel
theorem c280 : R 280 8 0xc1317c2f0bc2f0bc3b042630b26f04c2f17c130bc2f12c2f0bc2f0bc2f0b23309c24874de118460d8360f82e118260c3d60d82e178361390e118260d82e11846258360d8360c45b04c9b0ec1705c1305c1099c4896d1c3c60f82e0f876098910e11b0426b2ec3b06c1304c4b0ec1309c2304c2726c38506084d60d8260d8260d8360d836098364d836138fe084ce0d82e398260d826098460d8961d8260d82e398260d8360b8e17c99cbb0ec1704c4b0ec9b0e0b184e5c4c609836138912ba385a = true := by decide +kernel
theorem c288 : R 288 8 0xc2709c1309c2717c1b0927309c2704c1b09c2709c1704c2709c2709c27101e1836124e615866138661384e0b8661d84e1384e198260d84e0b82e138e613830fac3b17c2b1005184e13836138361384e138361390e1385ea78361384e13836138362b84e138961584e3f84e1384e8784e1384e1390972c4730c1705c3305c3312c3b47c443761388e1d826098260d84e1184e0d84e258768f888a0c1304c2304c2306c1308c1708c1307c1708c1308c1308c330ec1304c1b06c1b0620984e13836138361384e178b613836139361385e15836124d613836138361384e1384e2584e124be1384e13a195e = true := by decide +kernel
theorem c296 : R 296 8 0x32ed3305c1305c1704c4b4c0043261397699836138969800050c2709c1b09c1b09c270bd4f09c2709c1b09c1b09c270928309c249cc2709c272ec2709c27091849b66182e0b8660b8613b8765c30064c2709c2706c2706c270ac1b0928309c270bc3f0627f09c1b09c2706c2b0ac2709c2709c2709c2709170a56138660d8494184e098661384e164f6184ee1384e1382e398260d84e0d82e13848b643b0527f09c149ec3f06c2705c1704c145a1053b87e0b82e082c83a = true := by decide +kernel
theorem c304 : R 304 8 0xc1314c1304c1309c1305c1304c1314c270627305c1309c3b05c5304c1714c1309c2705c2704c7f142818361d8761d8761d8762b8760da661d886082330ec1b04c3b04c1b0e2870ec3b0ec1706c3b05c5304c1b0ac3b4cc3b10c107860d849438561984e1984e138661d84e13866098361389e0b84e3984e0c39b04c1304c1315c1b21c1704c1704c1304c7315c1305c3304c1704c7315c4706c3304c1704c5704c1709c7305c73042e588e0982639826098561982e11826198360982096c1304c2304c2306c1308c1708c1307c1708c1304c2304c230cc3b04c1306c1b06c188761384e0d84e0d84e13836139761385efd8361384e0d84e138361384e138961384e13c261384e1201140 = true := by decide +kernel
theorem c312 : R 312 8 0xc24a4c3f04c1306c270628f0ec48640f14984e1584612516083184ea3c24a2c3f06c27121882761384e0d84e0d84e13836139361385efd8361384e0d84e0d84e1384e9784e1384e124be1384e1389140c3b4cc5706cc096c48236138760982e0d84e0982e604ae241bb04c5304c1304c2704c1704c270628705c1314c1714c1309c3b06c1305c5304c2709c1709c131fc50a060d8fe0d8760d8560d84e0d8760c50e13831398260d8563f87613836098fe1d84f0984e098563f84e218e154 = true := by decide +kernel
theorem c320 : R 320 8 0xc2308c3b04c2304c2304c1304c130ac2304c1708c1304c130ac1b04c1306c107d61384e13836138361384e0d8494184e1787e0c5361384e0d84e0d84e1384e3f84e138961384e13848e052b06c7f06c3b06c2b1fc1b09c1b04c7306c2b06c7f0ac1b09c18a0c131fc5b0e29706c24a4c131fc1b09c2b04c5314c27091bcc860982609826098760987609826398214d8261d8214b8260d87e1c51e09876098a60982e3987609876098fe0982e29876244fe20371a4c14a6c270527b0fc1b09c1705c1709c2b0cc486d141836158461d8461d8714b8361d8fe158461d8413d87609836085161d8263f8561d8563982e09836098460c3615e9dc3f05c1704c3b121ac2760d876098713b87609876158e61d8260d8361d82608350b4 = true := by decide +kernel
theorem c328 : R 328 8 0x308c230ac230ac2308c1708c1708c2b08c230ac2305c330cc1704c730ac2306c3304c130cc1305c2b05c10aa611846118461184e11826118461584611856118660c556098363f856118462388e098361986615826158fe1383168c2308c2b08c2b08c2305c2305c230ac2305c330cc1704c730ac2306c3304c130cc1305c2b05c109b61986619866138315582e1982e0986619866138260b8263984e23836198660d826138260b84e0b8e60852b04c130ac130ac1b1fc1704c171cc1304c131cc1704c1704c730ac3b06c13042a704c130ac170ac8705c73042bd8260b8460984609836098215382e1182611866138261982e1d821518260b860fac1704c1305c2304c1304c1f05c1304c1b04c1308c170ac1f08c170ac1706c1b0429f08c20916198260b84609836118261189e11826118260d836118261582e0b82e098461184104 = true := by decide +kernel
theorem c336 : R 336 8 0xadc4711c441361388e238260d8762211b04c1304c2304c1b08c1308c4f08c1308c5706c2317c3b06c1706c1308c23081f5826198260b846098460984619826098a60d82e1182611826098ae0d8661d821598261d8360d82e0d8215255304c1304c1306c13042b305c1304c4304c5706c1304c3b06c1706c10a8c13041f5866198661986615866098661982619866198560d90e15826298360982619866098262b8ae1585629826118415ec2709c2309c2309c270ac1b09c870cc1b092af09c2711c4709c470ac2708c2b0cc2b09c2706c2709281866198661984e0c55e0b8660b82619866198360982e198661982e098e61388e0d866198360984e0982e1382e3982172 = true := by decide +kernel
theorem c344 : R 344 8 0xc1304c3b04c13042bf04c1304c2b04c1704c1304c3b05c130ac13041b986e2f826098460d8460b846098be1389e0d8460b89e098760d8260d82611846104130dc1304c1316c1f05c1f05c1f05c1708c1304c2706c1b0ac1708c3704c3704c3717c130ac1f05c7307c1707c170500f05c230833586e09826098b61582e0f82e0f82e09826158360d82e0f8261186e1b83e0983e1b83e0b83e1582e0a01e0b8e6145a309c2709c1b09c1b09c9b09c1b09c87092bb0ec1b09c2b09c7f09c2709c2709c24abc1b0624588e238315b836220f2bb04c4715c3b26c270ac13110c58315d82e198361983619836198361856e2b8661d84e0d8360b8360d86619860fa = true := by decide +kernel
theorem c352 : R 352 8 0xb4c270cc2b0cc2712c10750b18896782e0d8660b866258768e3a06ec4711c1705c2304c2023609826118261183609846098460983165846098460984619876098260d8360d83104c1b07c13062cb06c130ac1704c1307c13062c309c1f09c27062c704c1308c1304c20876098260982609836098260857e09831618260982609826098261d826098360d8360c43b04c1304c130ac1b1fc1704c1704c2b042bf05c1305c131cc171cc170ec3b05c13042b304c170ac1314c1305c171c2e58260b84609846098460d8260d82609826298460b8760857e098260b8360d836118410e = true := by decide +kernel
theorem c360 : R 360 8 0x30dc3709c2f042db12c133026304c443c5b60d8660d8660d8660b8660d83e0b8660b836198361983625876098360daf60d8360d830f44ab05c1704c1308c1308c1304c1f06c1307c1708c1708c1307c1708c1708c1704c2304c230cc3b04c1306c1306c18b461388e1d8260d84e105ae1da38f01bad709c330ac3309c4b041dc2c61388e2384e0d8762211b09c2709c2309c2706c272ec5f06c2721c2709c1b04c4709c5f09c530ac2709c2709c2708c1b0626d84e23876098361384625889698768e3b082 = true := by decide +kernel
theorem c368 : R 368 8 0xc44b9c2712c1b09c4712c3b471f83760b8317385e0d84e1982e1983e198361982e0b866198360d8360d84619860f0c2709c1b09c1b09c2706c2721c270b2e306c2709c4b06c2711c2709c2712c270928709c2709d0f09c2709c247d2d186e0d85e125c60f82e0f82e0f82e1659e0f82e0d84e0b8660f8361983e1b83e1785e1b83e0b83e0b83e0f82e0a01e0b8661864309c44b7c1304c1b09c2312c3b471f03c60b8216f826098361982e1983e198361982e0b866198360d8360d84619860f0c2711cc309c2706c2706c4b0ed1c800f184e1d8260983613841498765c3c86e = true := by decide +kernel
theorem c376 : R 376 8 0xc4705c3304c3b1107984e13836138361384e0d84e4384e17a9e0da8e138895d8362b84e138961584e3f84e1384e8784e1384e125e15ec4730c170cc170cc44adc4b0ed1cbb0f184e158461384e138561785611836125e613a8e238460d84e1584e118561384e2584e2b8461384e1384e1255304c1304c1309c18bcc1704c171cc1304c131cc1704c170cc171ac1305c7304c73512ef06c3304c171cc1309c1305c2712c171cc70d26105de0b8460b88e118961016aeb11c3b04c1306c2708c4b0ed1c7f0ed84e1d8260984e118261d8885a = true := by decide +kernel
theorem c384 : R 384 8 0xc270cc1b092fb09c130cc270cc2f12c3306d4709c5709c2705c7304c170ac1709c248923182e098260983e098360b83e0982609846118260d93623826118461037311cc309c2706c2706c4b0ed1c880dd83e0f82e0f82e25a6661876098886ec1f04c1f05c1f05c4b0ec4730d1f0ec108711982e0982609826118261183e098260f82e1182e118260f82e1182e1182609bfe0984609846198760989609836298768f936604399ac4730c170cc170cc4b0ed1cbd0c98417b82e1182e23846258405a = true := by decide +kernel
theorem c392 : R 392 8 0xc1704c1304c2304c1307c1b06c2305c2304c2305c2304c1f13c1304c1b04c1b04c2308c209161786e0985e2b85e2b8596d85e0985e1385e1386e0985e1785e258ee178561785e1384e4385e17a9e1785e17c3e178261585e1b8be178591870b05c1704c1308c1308c1304c1f06c1307c1708c1708c1307c1708c1708c1309c1308c1708c1307c1708c330ec1304c1b04c1b063358260985e0986e2d8261186e2d826118262d826fe5fe1b8b6098461b8b6098461b8261b866098562d8961b8be0b9ce0985617c3e1393617a9e16461d6c3705c1704c1316c1f05c1f07c1708c1304c2706c1f05c1f05c1708c1f0dc1f04c3717c130ac1f05c7307c1707c1705c230832182e0a5fe0d8660d866098260d83e0b8660b8660d83e0b8660b8460b82e0d8660d8660d8961d8260d836bd8260d8360c3d186c2709c1b09c1b09c2709c1b09c9b09c2f53c1b51c4b06c2711c5709c24bec2b09c7f09c2709d0f09c2709c248b2d18363f8361d836158fe0d84e0d82639836158363f8560d8fe098317d8262d8361d8960da89698263f8761384e098a62984e124519a = true := by decide +kernel
theorem c400 : R 400 8 0x30dc1304c1316c1f05c1f05c1f05c1708c1304c2706c1b05c7307c1704c230dc3707c130dc5b0dc2b07c171cc171cc70be615846158418782e1182e118561190e1858e398661582e1582e3834b09c2706c270630b09c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c248e2e584e2387e138361384e0d84e0d8961d8911a23309c270bc1b09c2709c2f53c1b09c2709c2706c2709c730ac271fc2709c2709c270930706c189661784e1784e1785e1785e1385e126061785e178961785efd85e1785ea785e1785e178561785e2d84e1390954c0c1b0cc1b0cc1b06c1b0cc170cc1b07c170cc2f06c1b0cc170cc1b07c4f0cc1b12c3b04c1b06d7b06c1b06c1b0c2e18260982611826118216d82611826118261b8b611826098b609846098460986e2f846198760989609836298768f936604d986 = true := by decide +kernel
theorem c408 : R 408 8 0x309c2b08c2709c2b0bc2b08c1b0930709c2711c2311c270ac2708c2b06c271cc2708c248c6098261182611836098460b8460983e0b846098460984619876098260d8360d83104c2308c2308c2b08c2b08c2305c2305c230ac2b08c2305c1708c2305c170cc3305c1704c730ac2306c3304c130cc2b05c2b05c10cd6118461184615846158461182e1182e11856158461182e0b8661982e0b826398561183619826098660982e1582e085cb0dc1304c1316c1f05c1f05c1708c1f05c1708c1304c2706c1b12c171cc1f05c10a7c370dc1f05c130ac3716c370ac1f05c171cc1f05c1f053858260983e098360b83e098260982609836118460d8360984611840d2c1304c2f04c3716c130dc5b04c1316c130b2df06c1308c3704c230dc130dc1316c3705c130bc2f26c370b3131630f04c230832186e0d85e126260f82e0f82e0b8460f82e1788e2b8361983e0b8361184e0b85e1b83e0b86e1583e1783e0b8660f82e0f82986 = true := by decide +kernel
theorem c416 : R 416 8 0xc14c8c270531f04c1b04c1705c1709c4f041198d8260b82026c3704c1304c5b07c1707c1707c1704c1307c1b06c1707c1308c1f0dc1f04c370dc1f07c1707c1f05c14c5c1708c20b96098261182611836098460b8460983e0b846098460984619876098260d8360d83104c1304c1308c1308c10bac1308c1308c130dc5b08c1304c2304c230cc3b04c4b04c1b14c3b47c9b30250a561383e13836138317584e0d84e4384e17a9e0d84e1384e0d84e0d8ae1384e25856138fe1384e13a1e1384e13849265cb09c2706c2706c2709c2706c2721c270bd4f06c2709c2706c2706c5709c2712c2b09c7f09c2709d0f09c2709c24922e584e23876098260983613846258768e48882 = true := by decide +kernel
theorem c424 : R 424 8 0xc1309c2704c23230798260b8360b846460f304c1705c170cc8c0108d8260b82e0b8418c0f307c1f07c1723c130e08d84e1d84e138261184e460005ac2709c2706c2706c2709c2706c24c9c130bc5b0632309c2706c1306c2704c2b09c2709c2709c270928184e0d8499384e0982e1384e158598e636138561382e158261582e13848e6 = true := by decide +kernel
theorem c432 : R 432 8 0x30dc1304c1316c2b05c1f05c1f05c1304c2b06c1b05c1f04c2307c3707c1307c3707c1f0ac170500f07c17052bd84e1384e0d84e1384e1585e2f8361384e1384e0d84e1391e158ae1384e138480584e1246309c2709c2309c2709c130bc5f06c2709c2704c1b09c24c9c130ac2709c2709c270921d85e098be1785e1785e1b8499785e1791e1b8261785e1785e1785e2d85e1785e178510ecbc1b04c2306c1b06c1704c1f05c330bc1b05c1b05c1307c4f0cc8f04c2306c1b06c1b06c189561b82e098262d83e0b83e0b82e0f82e0b84609826138360f82e0b83e0b82e1183e1b83e098560f8be1b8560f82e0b83e2783e0b83e0b829b8c2709c2708c2709c2709c5f0bc5f06d4723c1311c270932b17c2709c2709c2709c2487613836126561384e1385e47836a38561384e0b89e0989e13848c8 = true := by decide +kernel
theorem c440 : R 440 8 0x309c2709c1b09c1b09c2706c24d0c2709c2f0fc18cfc2706c2709c1b09c2705c2709c27091709661383612686138261384e166719b84e1384e0b836098360b84e122d8dccfc24cec3f06c2705c17041683166e1f82e0b820b20eb09c270833309c2717c2f17c1b09c2709c1306c2709c8f17c2b09c2709c2709c2482613826138361384e098364616b09c2709c2717c1317c1b09c2709c1306c1b09c7317c2b09c2709c27091cd84e1384e1184e1384e1384e0985e2d8361384e478262384e1391e098561384e1384e1384922 = true := by decide +kernel
theorem c448 : R 448 8 0x304c430fc630fc6323c402860d831a58ce1f87e1f8c64788064d2c1b10c3f0fc9f19c8f100b182609836098861f879a38ce478806ec1b06c1b06c1b06c1b09c6309d0b0fc7b09c6309cbb09c405f60982621a163187e319762016b09c2709c1b09c270bc5f09c2709c2706c270934309c5709c2709c2461c27091f58260b82e0b8619a30046 = true := by decide +kernel
theorem c456 : R 456 8 0xc430fc630fc4323c40236098861f8c61f8c64788050c1310d0b18c3f18337100a18262187e3187e3191e2014304c430fc630fc6323c40286098861f8c61f8c64788050c1b06c3706c1b0635304c2719c270fc3f1ec2718c2723c2710191a9836098861f879a78ce4788062 = true := by decide +kernel
theorem c464 : R 464 8 0xe7c1b04c4325c3cdfc6723c40317360d8260988685879b18c99d8806ce5c1b04c430fc3cd7c6723c40317260871e098262187e1f8c1bd91e201db04c1306c1310c3f0f37719c8f100ddc470e20701bf87e126f1bb879b81b311ce8dbceb0936b76c44d9cecd835cd6c1b06c44d3c9f09c3b3ac1305c14d51f58360d8c61f8c61f8c6478805a = true := by decide +kernel
theorem c472 : R 472 8 0x306c1306c4704c1319c3f0fc60ecc8f10105d985e2385e0d8361c68e1384862e43a704c1328c3f0f38b19c8f100d9826098ce2187e1f9d6478805ac1b06c630fc3cdbc6323c402d75e09a59c982608751d0739cc72e086a1a5826318ce1f87e1f879c39d19f91e218810ceac1b04c430fc3cd9c6723c403174e09831d18360d831c78361388613879c19de138ce1391e13880d0 = true := by decide +kernel
theorem c480 : R 480 8 0xc1310d0b18c3f18c409d0a18262192e3187e306362014306c34eec1b063af06c1b04c2719c270fc3f1ec2718c2723c27101a583609a5e3387e3c76e3191e2019306c1b06c1b4bc1b09c6309c3f0fc7b09c6309c8f09c405a60d8361b8360d8360c756087460d8360984e3384e1f87e1f84e3184e4784e203eb06c1b0dc18e6c1b06c1b04c2719c2742c3f1ec2718c24d0c27101a58360d86e0d831cb8360d826138ce1387e1f8f6138c61391e13880d2 = true := by decide +kernel
theorem c488 : R 488 8 0xf4c175ec4705c4711c13040b1a262382e120a306c1b0dc18f3c1b06c1b06c1b09c6709d0b0fc7b09c6309c43092806e60d8361b8360d8360d831e58360d8360984e3384e4b87e3d84e318499384e203eb063ccf2c1304c1b19c3f0f3c4c8c409f105861e7836198260986621a161e786338813c233cb06c1308c4325c3cefc64c7c403678e17889e077e0f88e2382e0b8286c = true := by decide +kernel
theorem c496 : R 496 8 0x306c1306c1b043e706c18f8c1b04c2718c270fc3f0fc2718c2723c27101cdf38362187e1f8c63191e20163e306c1310c3f0f0ff19c8f100c58360d8360c7be0d831c98360d84e3184e1f87e1f84e3184e4784e20373df04c130438f04c1306c4306c3f06c3f18c6306c8f06c405e61384e1384e17bb1ed836127ae13859e988e1384e1d84e1384e1384e1239bdb05c2705c3306c3306c1b06c2705c470cc1b05c2b11c1306c1b05c18726198661986613831eb82e1982e0b866198661984e1982e1982e2388e0b866198361990e0b8261390e0982e0b8e168 = true := by decide +kernel
theorem c504 : R 504 8 0xc1b093ef0ac130ac3309c2705c1305c3306c1b0ec3b0ec1309c1309c1705c17092098861f8c61f936c188046c1304c430fc630fc6323c402d68988e1182e0a0cb11c44f9c630fc3f18c8f103d83260d8360d88e238360d836138c613a161d87e138c613886127a8c8c4711c44f8c670fc3cfac8f103d0377d6178761d83e1d82e0b82858 = true := by decide +kernel
theorem c512 : R 512 8 0xc18eec630fc3f1833310c982d61d85e09871db84e138561216b09c2709c2704c2709c2717c1317c1b09c2709c1306c1b09c3717c2b09c5f0ac5f0921da5e098262187e3d8ce4d91e2019304c1310c3f18c3f18c8f100b58360d8362388e0d836138ce13a161d8f6127de1388613930bec1b06c3706c1b06c18f8c3378c1b04c2719c270fc3f1ec2726c24cac27101e184e138261384e167e6138be0d849f784e1385e09836a27d62188e098be1384e138490e = true := by decide +kernel
theorem c520 : R 520 8 0xc1b18c971bc3f18cbb100a18360d86e0d83201836138ce138de1f8f6138c61389613880bec1900c38fdc3b06c670fc3cffc6f12c40416088060d82609826218de1e7f6338962020bff0bc44fec1307c9f04c1713c2836609886378c61f8c62588050c18fdc670fc6f0fc6312c402d7ee0d8861f8de4f8ce2588058 = true := by decide +kernel
theorem c528 : R 528 8 0x18320b872058760d826238ce1f87a098862189096c1105c1b04c1304c430fc3d03c6710c48414130bc4503c1307c9f0434705c3b13c1440e098861f8c61f8c62189050c1902c670fc3f0fc6310c482d40b06c430fc3f27c6710c482cc0704c2f4ec1304c2709c5f040c78360d8c6378f2038c6258805a = true := by decide +kernel
theorem c536 : R 536 8 0x10fc130643b0642706c1b06c2710c270f41f27c2719c2710c27121a30dc1b10c970fcef19c43120b30cc1b10c3f0fc9f19c43120b30bc1b10c970fc9f19c40a20b30a42710c3f0fc6327c43120b3bd2118820f9de1f84e4f88e1e8306ec1310c3f18c3f18c43120a18360d86e0d8320b8360d836138ce1387e1f8f6138c61388613890d2 = true := by decide +kernel
theorem c544 : R 544 8 0x114c1b10c3f0fcef19c43120b313d0112cef06c2711c3027e088163387e1f8c64f8862416a1487e5187e1fbd6338862416704c1319c430fc3f27c43120b58363187e1f93e3188624142238268685609822208721a86217826087e9a58c63387e1f87e1e8464f8862051e24436218861f87e4f8ce218904f = true := by decide +kernel
theorem c552 : R 552 8 0x18360c8663387e1f87e318862419306c1b0642f19c970fc3f18c40a40dd1946319c3f0fc3d17c43120b319c1b04c430fc3d16c6710c4831c6306c430fc3f27c6710c482cc5d16c1b04c330c0771545304c670fc3f0f44f10c4831e188ae0d826098861f87a258ce2189078 = true := by decide +kernel
theorem c560 : R 560 8 0x4730bc451bc130ac470434f05c3b05c1440e09886378c61f8c621890508d60c88e3387e1f87e318862418f04d0f19c3f1ec9f18c43120b58360da1e3187e1f87e3188624192328863387e1f87e318862416706c1b0dc1b064570443b06c1b06c1b09c6709c3f0fc3f09c6309c4309c487860d872298ce1f87e1f8c62189064 = true := by decide +kernel
theorem c568 : R 568 8 0xc1b06c630fc630fc6310c482d62187e3187e218862411b04c430fc630fc6310c482861d8260987609826218261f8261f8263183637826242ab04c430fc630fc6310c482860d8361b8360c8ee0d8360d84e3384e3787e3d84e3184e2184e2434b064770ec10d4c4719c3f0f4731bc43121058623b83619826098863787a378ce2189082 = true := by decide +kernel
theorem c576 : R 576 8 0x619826098225f8260d8b610896098260d8b6198260988e77836198260d8260d821b382e0d826184da5d84e238361188e2786618167114b52c4af094ab74c331144b273c3064a75fc3306c191bc9f11c270ec2923c10fe35f05c151ec3305c54aa61982608946098362d84619826187860b8360b846098264f826198260d866098361477e0b82e0b8661852b06c1b0649f0dc270dc4f05c1727c1b0dc1304c1b0cc3709c34d6c270a49b0649707c3706c1b0c26d8360d84f078260c9260d8363e91e0d84e4f8360b8260983675898d2916178761290e4f89a4013e3f826179de088f61588e4f831ab89877 = true := by decide +kernel
theorem c584 : R 584 8 0xc1304c113ec1306c5b04c1304ced3dc1305c1b05c1304c1327c1304c1b04c18dec1705c17042593cc130bc453bc1309c470437705c3b051033ac2f3b4e70dc9f05c3027e0c9c61c9be0b8726d84a0d82e0b866086e08cc1304c1304c1306d6b04c130cc130cc1306c1306c1304c1b1cc130cc130c4b704c1b27c3304c1b3ac30a5609826098260dba6118660986609822598262f8362f846098260993e198260d83609836098be0d856086de138ae098617cc1135c13044d3044cf04c1b20c1306e95324c704c1304c312fcef064b92bc1b044a30649f0447113c9f06c130cc1b1cc7cff3c73a4891fc1b06c30eb60d8363e9560d86e1386e0982e0b93e0d86e098260d84f0782609832606d61785e1b86918 = true := by decide +kernel
theorem c592 : R 592 8 0x28f8362187a899de33886241670c51b06c1304c4349c3d39c6710c483c614a2a8989e098260b82e0816b04c13044fb04c1b16c1304e0540c1313c1b13c2304c137ac1304c1b17c1b0a38b05c1b05c309660982609826089f6098260ca1e1d82608a160982608a0a7f826098361f8721182609836389e2758360870e209c6098217cc3304c1381c130450b04c1b16c3907c1304c1b16c3304c133bc473bc1b0cc1306c730e383094df04c10a561982608a0e098362d84619826189ce098260d89e0982677866098362f836146fe0b82e0b8612ca027f8820e9ce1f84a7a9de1e9b06d = true := by decide +kernel
theorem c600 : R 600 8 0x14bc134352704c1115439463cd1d4330452306400e5c6319c3f0fc3f0f4fd2bc431029b12243876098761d8260987629871e685e1d8261d831e5826338264b8261f82251886378214a4630ec3b0ec3b0ec394ac3949c390ac3b0639304c6304c3f04c3f044fb10c6f04c488261d8729587213871c7826218261f826318267788637826242fa9382213826098861f87e309ee2189077c3b065230ec1304c4719c3f0f4f31bc43121198229183609826218de1e9de33886241e28ea32318ce1f87a8a9d62189063 = true := by decide +kernel
theorem c608 : R 608 8 0x61d8261d8761d8222b8760c8a6098260c756098ce0987e0987e0897e218de0989104c3b0e5290fc3b0e3a704ca304c3f04e0704c6710c6f04c485f6098a6098761ca560d826098be098360887609826298328f826098360c746398ce3987a859de218de3989154c3b04c3b0ec1304c3b1451b0e43704c18e7c1319c1325c130fc1141c431bc1312209826098ce1f87e1e976218905aa4a1f866098265187e1ea0633886241df04c1319c430fc3d2dc43120b58360d8360d8360d8c61f87a598c62189082 = true := by decide +kernel
theorem c616 : R 616 8 0x183609a1e3387e3caa6318862419306c3306c1b43c1b06c1b06c2718c270fc3f1ec2718c2710c27121a5836098320b8363387e1f8c2a5886241e304c1304c1304c130654f06c3304c3304c1152c1304c1b16c1b04c130cc9f0cc130641304c13063b309c2704c10b454b0bc477fc1b0640f06c27090c78261d876098761ca8e1ca861c88e09831d7826338261f8261f8226b886378262441304c3b04c1304c5304c1304c3b04c1304c1319c130fc114fc1134c1b1bc13121f58329ca6a998ce1f87a67886218906e = true := by decide +kernel
theorem c624 : R 624 8 0x304c1304c1316c2b05c1f05c1f05c1304c2b06c1b04c1305c2307c3707c130dc1707c1f07c2b05c1f05c20aa60d8761d8261c8d60d8761ca89dd826338261f8261f82631886378262439b06c1b05c351ac1950c1b06c1b06c2719c270fc3f1ec2718c2710c27121cd82619826098260983608aa6098260d8b60d82608a7e4f8360983609856098f9db84e15826084b306c1b0dc1b06c194ec1b06c1b06c2719c270fc3f1ec2718c2710c27121cd8360d8329b8ce1f87e1f8c6218906ec1b06c3706c1b0653306c1b06c1b06c2719c270fc3f1ec2718c2723c27101e18360d86aab8360ca5e0d8360d836138ce1387e1f8f6138c61388613890e6 = true := by decide +kernel
theorem c632 : R 632 8 0x304c1308c1308c1306c4308c1b04c195bc1304c1b14c330ec1159c1306c5304c1b06c1b062458260b84609846098360b846098461182611826098460b856098e60b8360d822b5846104630ec1304c1159c1304c1304c1304c730ec1304c1304c105a609822b18260d8360d8260d82e0982e098361d830a0c2308c2308c2308c2304c230456308c2308c1b0cc3304c2157c6b08c2308c1b0cc1308c530cc1304c5304c1b062d18260b8360b846098360b8360b84611826118260b826098462f836118560b8360d822ac46304c1708c1306c1704c1708c1306c1304c1304c2b13c1705c146460982e118260d82627846098462b8362f8760d82e0d82627840c8 = true := by decide +kernel
theorem c640 : R 640 8 0xc2308c2308c2308c1704c1704c5308c2308c1704c5305c1308c2306c1305c1315c5705c5705c109b609826098260b8260b8260b82629826098a62b8364382e098ae1d82e298260b8262b8ae0b8ae0b8262852b08c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c1708c2308c170cc1308c3305c1304c530ac17052e58461184611856118460b8460b82e11856118460b8460b8661982e0b846118460b866098461982e09826298560b82972c3b04c3b04c1304c1310c130fc130fc1318c1b1bc10af169826098460b8360b8460d8260caee19826118660b8561987609836298260d8360b8360982122c2308c1305c2305c2308c2304c2306c1708c1308c4f08c1308c2308c5708c1306c230cc170ac230cc330ac5f04c1706c1706c115cc1705c2308399876098261d82609886098960987e098c60d8de08ac8aa = true := by decide +kernel
theorem c648 : R 648 8 0x57f85c4711c4418e098660982e0d82e11826118660982629836098361982e1182611826098ae0d8260d8a6098261d8360d82e0d822bc5cb04c1706c1708c3304c1b08c1308c1706c1708c3308c3305c2b04c1b08c1306c1706c13042458260b8360b8460983609822bd82e0d82e11866138261982e158260d846098260b8360982122c330cc330cc330ac3304c5b0cc130cc330cc2b06c8706c3315c2b04c5306c1304c230cc1304c2b15c2b0ac50af61b8362b83e2b8ae0f82e0b83e0b83e0b85e2383e0d83e0b84e0d85e178ae0f85e0f85e0f82e0f86e0f83e0a57b06c2715c2306c4704c1b14c1b09c1704c1b05c1304c470ac2304c106e609826098260d8260b82e0982e098a609826298ae0d90e0b8b60b82e098ae1d8362984609826158ae158a954 = true := by decide +kernel
theorem c656 : R 656 8 0xc1b06c2f09c2707c2707c2706c1709c1b09c1b09c1b20c2706c2f0bc1f09c2f09c2f07c1d62c2707c2707c1705c27092f98260b826098b60f82e0f82e0f82e0eb160b84609826138360f8261182e0d82e158361b83e0986e2f82e3586e1583e0b8e60f82e0f82e0f82e0a73304c1304c1306dd308c3304c330458708c1308c5f06c5f0857f08c3308c1306c3b04c7317c1b14c38f4cd715c13042e561c1785c4705c4730c470ac270ac1315103826138e6098761184e1184e0984609856098260d8262782611828d2d0311cc305c270ec4423680b06238760988e12afe1d88864b060b84e0b86619836198361382e23836198360b8561388e118260d8360b8360d8660d83121 = true := by decide +kernel
theorem c664 : R 664 8 0x309c130656306c2707c1b04c2b07c1306c2715c1304c2707c2706c186e60b8260982e118260983e0d8361182e11866118660b856098260d82e0d826118261184118c1b07c2707c1306c130ac1f04c1304c3709c1704c2707c2709c1965c1b06c4f04c130823186e09826098b60f82e0f82e0f82e098260f8360d82e1183e098460f86e0f8261b86e0f83e0b83e0f82e0ab260f82e1184186c2709c2709c2f74c1960c1b093d709c2f53c1961c2711c2709c3b09c2b09c7f09c2709c2715c2721c27092a984611846118461184e118262d84615846118561184e0c7ae098562d846118461388e098461986613826298561384972c370456307c1707c1705c1f05c1f07c1704c1307c1b06c1716c1b05c1f0dc3705c370dc130ac1f07c1707c1caf60982e098262d8560b83e0f82e0f82e09826158360d8662b83e098460f86e1b82e1b83e1b83e0f83e1582e0ab1968 = true := by decide +kernel
theorem c672 : R 672 8 0xc2308c2308c2b08c2305c2305c2305c2b08c2305c2305c330cc170ac1708c2305c3304c230cc1704c131cc2b05c14b96098260d8860983609822b38260cb3e09826098260d8260d8460d8360d826083eb04c1304c130ac1b1fc1704c1705c130ac1159c1704c1704c7305c7305c3b0ec1704c10acc3305c1304c5314c1705c70be60d8460d8460d88e09836298260d826238ae1182609880b4c1304c1304c1b04c1704c7305c1314c1304c5315c1b21c1704c570ec1304c5715c2b15c131cc509b60982e0d82e118260d846098460b8360b846198461982e158260d846098360b8360982118c130459b04c130dc2774c3704c5b0dc3704c1374c130bd030dc1306c130dc130dc1316c3705c130ac2f0bddb0bc2f0dc10c3609826098260cb3611822c184609846098362d826198661186609836098260d8a61c7b61388e0982140 = true := by decide +kernel
theorem c680 : R 680 8 0xc3b04c130ec1304ca304c3f04c3f04c6306c6f04c485561d826098261d826098860992e0987e098c60d8de09890b4c3b0ec3b0ec396ac3b0ec394ac38f7c1318c130fc130fc1318c431bc13121e18360d8360cb560ca4e0d8360d8360d84e3184e1f87e1f84e3184e2184e243c2d5832158c61f87e1f8c62189063b560884e09826098260d8860d87e0d87e318c60d8860d890bdc1304c1b05c1b08c1308c13065a704c2304c1306c1306c2304c1b06c1b04c107d60d83e09832d383609856098260f8260cb3e1383e1384e0cb4609826118260984104 = true := by decide +kernel
theorem c688 : R 688 8 0x311c471146319c3f0f5b710c495f0dd6dc3b0ec3813e1d8260d87609872d78761d87629831f3826318261f8261f8263188637826243eb06c1306c1b045af065b306c1b06c1b06c2718c270fc3f0fc2718c2710c27121f5876098761d8260987629872d9872318260c7c6098ce0987e0987e0821e218de098910ec316cc1b0cc1304c430fc3c42c6710c48415af0646318c3f0fc3f18c43120c788ad7836098861f87e318c6218906e = true := by decide +kernel
theorem c696 : R 696 8 0x306c1b0446319c3f0fc3d73c40b40dd73c2706c1309c230408b8760d8261d87608b96098361cb8e1d8761d8260b8361d826218761cb6e1d826998890ec1b095c70ac130ac3309c27045c30ec270ec3b0ec1309c1309c4f05c17091e18362388e0d88e08b66978ce1f87add88624b0896c1b06c1b06c1306c5306c256fc1b06c7d6ec1306c5305c1306c53095b704c1b14c1b093eb4ec2b06c1b06c1b13c30b95bb0ac2f0ec3b0ac270ec274ec1705c5440e2388e22b5e0d8c61f87e3188624b0078 = true := by decide +kernel
theorem c704 : R 704 8 0x306c2576c2b04c2b0cc2709c1316c3b0ac3b0cc5705c2b09c4f05c17091cd88aeb8363187e1f8c621892e8192eb832318c61f87e1f8c62189063bae0d8262187e1f8c6318862418ee988e1d8262384e1d8884fba60b86619836198361382e0b8660b866138260d8360b8360d8660d830e5c1305c2306c2304c2304c1b05c2308c1708c1304c1b05c1b04c106960d8362388e0d836138ce1387e1d87e12b8e1388613890b4 = true := by decide +kernel
theorem c712 : R 712 8 0x18362388e0d88e0c8d6f9876318761f8761f87631876205d62432309c3b09c2704c2709c2717c1317c1b09c2b17c1b09c5f0ac2708c2717c2b17c248261387609826618460987050d0f10c3f1ec6727c43120a18360d8360d8360d84e3384e1f8761f84aed84e2184e242d306c1b0446319c3f0fc3d77c40b50dd77c2706c1304c230cc1027e1d836098761d826098361cbb61d8761d8260b8361d826298360d87699888f0 = true := by decide +kernel
theorem c720 : R 720 8 0xc1304c1304c5316cc70dc130dc130dc1304c1314c3b0ec1b04c1304c230dc130dc130dc130bc2f0dc2f05c370dc30b960d8fe0d8760d8560d84e0d8263f8b2f38760cb8e13831f78262d8361da5e1cb760d8262186613c26138261584e159097cc1314c1304c1309c1305c1305c53055e304c1314c27063ef05c1704c3b0ec1b14c1304c531cc2709c1304c1705c30b962187e3187e63886d411b04c1310c3f18c3f18c43120b5a06239860b8660b8261d8885ac1304c1706c1708c1b08c1308c1306c1708c3308c1708c1304c1306c1306c1706c13042318461184611856118460b8460b82e11856118460b8460b8661982e1582e118460b866098461182e15826298560b82972 = true := by decide +kernel
theorem c728 : R 728 8 0xc2706c2709c2f09c2709c2f53c1b09c2709cc306c2709c370ac271fc2709c2709c270ac2891687826098861f8f632be62189064c1304c430fc630fc6310c482d60d8361b8360d832d9bc6098360d836138ce1387e1f8f612bde13886125f0f0c131cc1304c1309c1305c3704c171cc1304c131cc17065ef05c131cc1705c13515cf06c8704c171cc1309c2726c2709c170cc30cd60d84af784e1984e1382e1782e19836a384e138660d89e0984e1382e0b84e398ae2a43b17c517ac4f1f5e705c5178c1741c53745c96fc531cc53763f316c5f05c4c786098a6098260984e0982e0982e2982af584e0cb8e0b8262982e2982e638761d8363f826098a63984e138260982e0b8617c = true := by decide +kernel
theorem c736 : R 736 8 0x309c2709c2309c2709c5f0bc5f06c2709c2704c1b09c2723c5f0ac2709c5f09c2709c248c61384e138461384e138be098be0d84e1384e098360d84e1b8be1584e158ae2f84904c1304c1308c1330c1317c2304c2304c4706c1317c1b14c3b4cc1311c5f081e182609a5e098260d8b609822f98260b8360b826098264f8260d8260d9360b82e0b8210ec3b08c1304c3b04c1304c4304c3f04c3f04c6306c6f04c485f6098460982e0d8460d84609846098360b8461182e1186609836118260d82e0d8260843b06c4711c4711c1b11c4555df30ec630ec3f0ec3f0ec630ec40c2c486e61d8461d876098761d87609a9e0d8761d8761d88e15822a98562b8764280e1584e1384918 = true := by decide +kernel
theorem c744 : R 744 2 0x304c1708c1306c1313c2304c2315c1b17c3b06c1706c4f0817d84e1384e1184e1384e2f8262f836138562f836138be1584e1184e158462f848fa = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (appendSafe (cs c192) (cs c200))) (appendSafe (cs c208) (appendSafe (cs c216) (cs c224)))) (appendSafe (appendSafe (cs c232) (appendSafe (cs c240) (cs c248))) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (cs c304) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (cs c328) (appendSafe (cs c336) (cs c344))) (appendSafe (cs c352) (appendSafe (cs c360) (cs c368))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c376) (cs c384)) (appendSafe (cs c392) (appendSafe (cs c400) (cs c408)))) (appendSafe (appendSafe (cs c416) (appendSafe (cs c424) (cs c432))) (appendSafe (cs c440) (appendSafe (cs c448) (cs c456))))) (appendSafe (appendSafe (appendSafe (cs c464) (appendSafe (cs c472) (cs c480))) (appendSafe (cs c488) (appendSafe (cs c496) (cs c504)))) (appendSafe (appendSafe (cs c512) (appendSafe (cs c520) (cs c528))) (appendSafe (cs c536) (appendSafe (cs c544) (cs c552)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c560) (appendSafe (cs c568) (cs c576))) (appendSafe (cs c584) (appendSafe (cs c592) (cs c600)))) (appendSafe (appendSafe (cs c608) (appendSafe (cs c616) (cs c624))) (appendSafe (cs c632) (appendSafe (cs c640) (cs c648))))) (appendSafe (appendSafe (appendSafe (cs c656) (appendSafe (cs c664) (cs c672))) (appendSafe (cs c680) (appendSafe (cs c688) (cs c696)))) (appendSafe (appendSafe (cs c704) (appendSafe (cs c712) (cs c720))) (appendSafe (cs c728) (appendSafe (cs c736) (cs c744))))))))
end Cpd4
namespace Cpd3
def R := chunk book pd3 pd4 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd3 i n := chunkSafe Cpd4.safe ok
theorem c0 : R 0 8 0x305c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1f13c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f0549d8360f8361b86e1383e1383e0f89e1383e0f89e1383e0d8361784e1383e0f82e1383e0f82e138301184e0d84e0f8364184e1b8361b84e0d85e0f85e0f85e0f85e0f84e1783e0e03e0f82e0b8d262c1704c1304c1308c1308c1705c1006c3308c1308c1306c5308c1f04c1307c1708c1708c1307c1708c1708c1304c1308c1308c330ec1312c1306c530ed5326ccc0141182e0a02e0d8660d8660b82e0d82e0d8360d8660d8660d84e3f866098260d83e0b8660b8660d83e0b8660b8460b82e0d8660d8660d8961d8260d836db8360d8360c00212c1705c3704c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1708c172ec1f13c1708c171ac1304c2706c1b0ac1708c3704c3704c3717c130ac1f07c1707c1707c170501305c23084d982e0b86e0b85e1201e0f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0f95e0b8460f82e398280583e0b82e1600e1390e0b8460f8300183e0b82e178561b8560f86e0f85e2583e0b82e0f82e0f82a76c1b06c1b06c1306c1307c1706c1b06c5709c2b04c1b14c1309c5b04c1f09c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c1f09c1f04c1707c1b05c1f04c1707c1b0552982e0b86e0b826098b60f82e0f82e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82a9e = true := by decide +kernel
theorem c8 : R 8 8 0x305c1704c1704c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f07c1707c4f05c2305c6b04c1307c1b0dc1707c1704c2307c370dc1705c3704c2b05c1f07c1707c1707c1707c17054c584e158461384e1385617856118361206e1784e238401784e1584e118561384e15856160761789625896179b617a561791e160199ac1304c1304c270603705c1305c7304c1304c7305c1305c3305c6b04c1705c4f04c240cc1b0cc1305c7304c2704c2704c7f05c4b05cff12c4b36c9305d2b05008ff6100660b8460b88e11896259b6259b6959180225af04c1304c7304c1b06c3305c2304c170cc1b04c3b06c4b06c4b06c8f06c4b36c9306cab06000986098b6098260985e0986e2d8261186e2d82611826098b6098261b8481386e19826118b63586e2f86e2f826118262d8261602e1b8b6098461b8b6098461b8261b866098562d8961b8be0b9ce0985617a3617936179ae1601abcc1705c3704c1304c5b07c1707c1705c2307c1705c2304c1707c1705c1f05c1708c171ac1f05c1c0ac1708c1304c1f06c1b12c1708c1f05c1308c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f0550182e0b86e0b85e1204e0f82e0f82e0b8660f82e0b8660d82e0b83e0b83e0b82e1982e5383e0b83ebf82e198580d83e0b8360f82e0b8660f82e0b8660f86e0f82e17896178561b8b60f82e0bb3e0f82e0f82e0f82e0a012b2 = true := by decide +kernel
theorem c16 : R 16 8 0xc3704c1304c5b07c1707c1707c1704c1307c1b07c1308c1f04c2307c370dc370dc3707c1f05c1f07c170504707c4b12c4b0dc9307cab0702b07c48eb60d90e0d88e0d8ae0d84e0d88e0d90e2b83613a9e0d8ae4388e2b90e2384e0d8ae2b8563f84e138481b8502185695896258566d8564604e2070b08c2308c2308c2308c3308c1308c2308c1b0cc3304c1708c230ac2306c3304c4f08c3308c1304c1b06c5312c5312c5312c5324c7f2a0231038585611856118d60b8460b84615846438660b8460b8562f8560b82e27896258962f926279500f87936c3306c4711c330cc4711cc311c170cc3305c3306c1b11c380cc3b12c3b4ac3b36c3b12c3b36c3b2301b102a988e0d846238460d88e4388e238762385611846138462383619870178701f8762587647876258766d8765402e205a308c230ac230ac2308c1708c1708c2b08c2305c2305c330cc1705c130ac2306c3305c130cc2b04c2b05c1705c4b05c4b14c4b16c9305cab05010e660b82e0982e098262d8560b83e0b83e2782e1186e098a61582e1582e0b83e0f82e0f89e0b8460b8d609826158360d82e1582e098460b83e1b86e1b83e278261583e0f83e278560b82e3583e0b82a6c = true := by decide +kernel
theorem c24 : R 24 8 0x182609826098262d8261186e0986e0986e1b8263f826098b6098be098461b8483586e1b8261b8260992609846160ce1b8260d8263f85e2b8262f86e0b82e1b82e0b85e17aee1b8261b86e0b82a62c2f09c2f31c1317c2f0bc8818c270bc2f15c1322c5317c270b05f0bc1f05c2f31c3b1705b0b05709c130bc5f04c2f17c2f0bc2f0bc2f5dc2f0bc2f0dc5f07c1305c2f0bc1f07c1f0bc170b4b185e178ae1785617856178261785e1385ecb8ee1585e15826459061586e4586e1385e179561784e178482984e1785e3b85e1791e0985e2d85e1b8261785e6b85e179561785e9d85e179fe1785e9585e17a36178582785e179aac6c1b07c1b0dc3709c1f09c1f07c4f09c1f07c4f09c1f06c1b0bc2709c1f07c1709c1f07c1709c1f05c2706c2707c1b20c270dc1b0dc2706c2f07c2f07c2f07c2f07c1f05c1709c1f09c1f07cbb09c1f07c4f09c1d4f6cb876098360f8360f89e0f82e1382e47826679567d9fe95aa025998dca613836138360f82e1383613b2e15836138fe0985e2d8360f82e1382e17836138361383613896098360f8261384e139561384ef384e0d8360f8262783e1382e0f8260b83e1382a35c1705c3705c2f0904f07c1707c1705c1f13c1708c3705c1707c1707c1705c1f05c1707c4f07c4f05c330b04b07c1706c1f05c1707c1705c3307c3707c2f23c1f17c370ac1f05c1707c1f05c1707c17055018a62f8be298be1b8502186e698be1b8be2f8a62f8a63a07e1b8b61b8a61b8a61ba0e418a6578bebc0761b8ee1b86972 = true := by decide +kernel
theorem c32 : R 32 8 0xc57150970ac1309c1f05c5715c2715c2b0bc2b04c1b0909309c1f0bc1f05c474fc2b0bc2b04c5708c2f06c274fc270bc5715c1304c4b0b08f09c2709c1314c1f0ac1709c2707c2705c2707c1f09c153b4583e0b84e0d84e0d84e0f85e0f82e0d848438ae0d84e43856178560d83e0f83e0d84e0d84e0d86e0984e258760d84e0f82e2b83e0b84e0f82e2b83e0b84e1384e9584e13b86128db06c1b06c1b0908304c1b05c1b06c1b57c2704c1b14c1309c5b04c1f09c1f04c1b06c2f09c5704c1b14c1b09c5704c2714c1306c1309c270ac1f09c1304c1f04c170642582e0b8260b826098b60f82e0f82e0f82e0f8860b8461b8203f83e0b83e0b82e0f82e118283d83e2783e2782e118260983e0d83e098460b8360b8560f86e0f8261b8be0b8d61b8560f83e0b83e0b83e0b83e0b82a9ec1b0dc3706c3709c2c1dc270dc3717c3717c270dd4b34c3717c270dc1b06cc72207309c370dc5b09c370dc5b09c3709c1b09c3706c8309c3706c830dc5b05c8b12c8b26c8b5ec8818c2706c270dc270dc270dc270d55185e1385e6385e1585e1585e440ee1385e178ae178561785617916eb8560f82e1798e1785e1385e120de1385e178ee178561785835826178b61785e2b85e179ae1785e178582f83e0f83e1782e178ee2b85e178c60f8260aaf3310730bc3b04c3706c3709c2f17c1b05c3819c1311ccc16c1b11c63061cd8360d98e0d8260d8261b82e0c0de0d8260d8a60984e398260f82e0d82e0d8360d8260d8260d8260982609836679367c0ae0f84e0f8360b86e0d8661b8362d83e0982a12 = true := by decide +kernel
theorem c40 : R 40 8 0x315c5709c2704c2704c2707c5709c470bc270bc5704c5716c270bc5704c5716c2f06c2757c1306c1706c2706c2f0bc2f0bc2f090bf0bc2f06c1b14c2705c1f09c2707c2705c1f09c2707c2709c1f094ed8561584e13826138261383e1584e4585e138ee1582615856138ee15826158560d84e2b8260d82e0d84e0d85e1785e1785e1785e121761382e0f84e1383e0b84e1216e1382e0f84e1383e1382e2d84a76c1b07c1b0dc3709c1f09c1f07c4f09c1f07c4f09c1f06c1b0bc2709c1f07c1709c1f07c1706c1707c2706c2707c1b20c270dc1b0dc2706c2f07c2f07c2f07c2f07c270bc1f070b309c1f09c1f070af09c1f07c4f09c1d5961986619846198461986619856098361985609866118661186635856198560d90e098b619856158661984619846158560d90e0d8662b8260b8560d82609866098262b8ae09856158360b8a258c1b06c1b06c1307c1306c1b06c5709c1306c5304c1306c5307c2707c1706c1b0bc2709c1306c3304c130dc1309c1b0ac1b14c2709c1304c1b04c1707c1b06c14ff60d8360d836438ae0d8ae0d8ae2b836118560d8360d8ae2b8ae2b836198a8558ae19836118ae35856158362b8362b8362b8660d866158361785e2b8ae2b85e158ae9f85e178361986613856158ae138562aa2b04c1704c1029c1308c1308c130dc130dc1428c3308c1308c1306c5308c1304c1304c1308c1308c1f04c3307c170ec130ac130dc5b0ec370ac330ec130ed5026ccc234258ae2a13e158261383e0b8ae2b84e2b8560d84e3f84e1783e1783e0b88e9f856178560d8ae4384e178ae1384e178ae2b82609836161361384e0f8260b83e1582e1384e0f84e13a560f83e1382a62 = true := by decide +kernel
theorem c48 : R 48 8 0x38c1304c131cc1306c130cc1708c1304c3306c1033c1304c1b28c1b25c1b63c1b4f05b24c1b10c1b1228d84e0d8486f84e17836121b06a1a06784e1382e0b85e2585e258962585e2585ebb85e2185e464b306c1b06c1b04c1b04c1b04c1b06c1b210c706c1306c5304c271cc130dc270dc1306c1b21c1b11d3f06c5721c1306c3306c5721c1306c3306c1306c4b04c271cc130dc13060a73309f3e0970b08b0dc1316c3706c5b0dc1316c3706c597260d8360d8ae0d84e0983e1383e0b8360d8362b84e0d8260983e1383e0b8360d85e138ae0d8362b8ae09836198260986e0984e0d8560f84e098260f83e0f8262783e0d82a1cc1b06c1b06c1306c1307c1309c1b04c1b14c1b090cb04c1b09c1f06c1b0bc2706c2712c1306c3306c5715c1306c5306c1304c130dc1309c2709c2707c2706c1314c1f06c1707c1305c1b0607d3162b8a86384e0d84e0d83e0b84e2b84e2b84e0d84e3f84e17a760d84e17ce60b88e9f84e178ae1384e178ae0d8ae4384e178ae0d8ae4384e258260d8585184e13b861384e138484983e138484383e0982e0f84e0b83e0982e0f84e0ab6b06c1b06c1b04c1b04c1f05c1b06c1b15c2706c2716c1f09c1f05c1b06c2f09c1b15c5704c1b0cc1b15c5704c1b0cc1b04c1304c3704c2709c2709c1f09c1f04c1707c1b05c1f04c1707c1b054c5826098261182611826098a6158260d8260989e098460986609846298d609826158363f8361b8b60982e2c1860984609866098a6158560d8fe0d8a62a156098660d82609826098b6098461384e0989e1590e0982e0d82e280f2c6 = true := by decide +kernel
theorem c56 : R 56 8 0x60d85611876118761c2260d8763f856118761021e09836081fe098561d8563982e198be101ae09896098960989609896099264795609881b8c1b0ec3842c130ec2b1cc1304c1b06c13040d304c4b04c4b0410704c4b04c4b23cab04c409140c270ac203fc1033c4b12c8f12c4819cab1012784e138461384e158361390e1385e138460d84e138561584e1384e1384e138587d85e4a13e5985e4d85e4785e5585e205f311c1708c1705ca3250f74fc9b23cab1010584e158461384e138561785611836121de1384e238407184e1584e11856138486f84e1384e138587985e4a12e5985e6385e2185e7f85e246e304c1304c1309c183bc1704c171cc1304c131cc1704c170cc171ac1305c7304c73090eb06c3304c171cc1309c1305c2436c171cc7305ca305cfc24cb017c9305c4305c490e6101d60b8460b88e101a65192873a7e638867f890a0 = true := by decide +kernel
theorem c64 : R 64 8 0x184e23876098260d84e102061da387024e4a2469f98e542d24613836138360f82e1384e15836138fe0985e2d8360f85e0f82e0f83e13836138360b8ae1391e098360f8261384ee184e1384e13b1e1384e0f8262783e1382e0f8260b83e1382a37c1305c2304c2306c1b08c1304c2305c3b0411f05c1b06c2308c1b12c1b12c1b12c1b24c272ac1b12c1b102a982609826098560d8fe0b8260b826158208f82e0982e098e60b82e098761d82e098260982e158260982e0b8e60b8960b896258962d9260b9560b881d6c2308c2b08c2b08c2305c2305c2308c2308c230ac2305c330cc1713c2308c2b08c1b0cc3304c130ac1705c7305ca305c4b140ab16c6705c6f05c3ceb61184615846158461182e1182e11856118460b8460b8661982e098e6158460d86609826198560b8560b8260b9460b92e29a7e2d8ce0b8de0b891ccc1b1fc1b0ec1b0ac7f06c2706c131cc1b0ac1b1fc2b06c130611704c5b06c3844c1b0910304c1b09c2b04c5314c27090df1611b16c4b12c4b16c4b23cab16c40ff6138660d8488b84e098661621e182161384e0b8e61982e1582e0b84e121b617896179ee2589617896160d61791e178817c = true := by decide +kernel
theorem c72 : R 72 8 0x30dc1304c1316c1f05c1f05c1f05c1304c1f06c1b05c2307c1308c1f0dc1f04c370dc1f07c1707c1f05c144cc1708c2307ca032d5f0dc6707c6f07c4b07c3cfa61384e0d84e0d84e138361390e1385ea78361384e13836138362b84e1222e1584e3f84e1384e8784e1384e121de1625e179e8639661798e17b29ccc1304c2304c2306c1308c1708c1307c1708c1304c2305c2304c1f13c230cc3b04c1306c1b06c1b06ca306c9706d5f06c9309ca8cd61b82e098262d83e0b83e0b82e1183e0b82e118260984e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b82e3983e0b83e0b83e5017e5986e4983e5484b08c2308c2308c2308c3308c1308c2308c1b0cc3304c2308c230ac2306c3304c2308c3308c130ec1b06c5310c530fc530fc5319c7f1b0231238585611856118d60b8460b84615846438660b8460b8562f8560b8e6279461f8f62f8ce278d80f89136c4730c1705c3305c3042c3b470eb28cf44ad3f31d945560d8360d8260d8260f8260c2560d8260d8a60984e398260f82e1b86e0d8260d826098360d8260c20e0984e3982609836661ee7c1ce0f84e0f8260b83e0d82e0f8262783e0d82a30 = true := by decide +kernel
theorem c80 : R 80 8 0x60d8ae1188e1188e222960d88e438be1188e1188e1d83619830a1856238ae3982e2b82e082761d8de1d8de1d8de1d8de1d8ce2395621881b8c1b11c4711c3b11c571cc1305c1b061370ec6f0ec6f0ec630ec6f0ec6311cab10c408751c5450c1704c471bc6f1bc6319cab10c6c44e1384e138561184e1385e0d8be1184e1184e1383609846138489f8be1584e118561585e3185e378de3785e3185e5585e2185e7e66b08c1705c230813708c6f1bc631bc632ac433f12d84e0d8489f84e17836122709b8362f89e178de178de378de178c6178ce17886179190ec1b0dc3706c3709c2c4bc270dc3717c3717c270dd4b34c3717c270dc3706c3706c8849c270dc3716c270dc3716c2706c2706c270dc1b20c3446c270dc1f41c1b20c1b20c3722e17220fb22d7b220f309c8b09c3709c3709c3709c356d60982615826158363f82e0982e0b826158263982e0982e098e60b82e098761d82e0982e0982e158260982e0b8e60b8960b896258962d9260b9560b881e0 = true := by decide +kernel
theorem c88 : R 88 8 0xc2706c2458c2706c2457c245615454c1713c2709c2f10c2f0fc3f1ec2f18c2f19c2f1bc2f1225982609826098ae0d90e0b8261182e09826098e60b8260b8263982e0b8262388e0b8260d8260b8ae0b8260b8e60b82e3782e378de378563382e5582e207830dc170bc5715c1f05c1f05c1f05c2f11c1f05c2307c1705c2705c1f0dc1f0bc1f0dc1f05c1f07c4f07c1f1bc6f1bc7719c1f2ac1f2ac1f1038588e0b8460d846118361184e118461182e23830a78360982e138de138de138de1d8ce13956138de138814ac2308c2308c2308c2305c2308c1708c2308c2305c2305c1704c2308c1304c1715c7305c1305c1705c6f05cab14c6f0ac6705c6f05c40d7609826098262b8364382e0982e098260829e0b8260b8263982e0b8262388e0b8260d8260b8ae0b8260b8e60b82e3782e378de378563182e5582e2075b04c1304c2b08c1304c1b0ec5f08c1308c1306c3051c5f08cc304c5706c6306c6f06c6f06c632acab04c4304c6cb460d90e0d88e0d8ae438362b86e0d84e0d8ae0d90e2b8362b8364385615836222960d8ae0c28e0d84e2b8489f84e158ce158de378de158c62b95621881e0 = true := by decide +kernel
theorem c96 : R 96 8 0x61384e1184e138560d84e3f84e1784e11836123061585613848bf84e1384e1385e3185e1f87e3d85e3185e5585e5585e2061b0ec1708c170617710c3f18c3f18cab2ac404660c1b06c1306c5306c1b15c130617305c1305c1b09c4309c3f09c3f18c6709cab09cab09c3c94e13836122fe1384e162f0ba2e62b82e1184e0982e0b84e1385e2185e1f87e3d85e3185e3385e5585e2052b09c2709c1308c2706c245bc2717c2309c230916709c2b08c270916317c2b09c2309c2709c270bc630bc3f0fc7b0bc630bc6f0bd2b0b00cdc6098260982613830b782e398260b826098263982e0982e398263982e2782639848b582e398260b8a60982e122be0b84e0b8860b8de1f8f6318ce0ba560a011f4b58460b82e11840ab8462187e3187e318de940089db3826098263982609826098260982609826082a60d8860d87e0d8de0d87e318ce0d9560c00129 = true := by decide +kernel
theorem c104 : R 104 8 0x18761d876098461d8761c35e1d8be118761187611870c78be103062387615826098c60987e0987e098c6098d8298961d87986c1304c1304c3b0e1af06c1304c1304c5304c5306c1306c1314c1313c1314c3b0ec1b04c1062c130ec1314c1b1cc431cc6f1cc3f18c6765c4b1fc3ceb61384e138360b84e0d84e2b8361235613826178b60c34e12328c7836138ae138561384e122fe13848b184e178ce1787e1f8f6178c617919b8c2704c1b091ab09c1304c2707c7468c106618b09c1714c1305c1709c2457c2f10c2f1bc3f1ec2f18c2f19c2f23c2f102f9898d384e2634608320c382e0b8be27820bc2b62187e1e33e33918d2cd8260a2e8ab8861f8c61f8c6461af2e138ae10326082a62187e3787e318ce5588093c63161430e278561c2e62187e1f8c6338de258789d = true := by decide +kernel
theorem c112 : R 112 8 0xc2308c2308c2308c1708c2305c1704c2308c2308c2308c1708c2308c1304c5715c2b04c1705c3305c6705c9314c930cc6705c9316c40d760d8760984609826098be11826118260d8671f8be11856138363383633836498363392649826218263052b0bc3704c2f16c2f0bc1304c2f0bc2705c3705c370bc2f0bc2f22c6724c9322def22c6722c9322c4322c64aa6098ae2f8ae158ce33926f78ce498863020b06c7f06c3b06c2706c1306c3b06c7f0ac1b09c1b1fc1313c5f0ac7f0ec2706c106bc1b04c246ac130ac245bc2716c6316c6f0fc7b16c6365c8f0ac40f061b82e098262d83e0b83e0b83e0b8260983e0d83e0b8460f82e0b83e1b83e1b83e0983e0b8660f83e0b83e2187e3d86e3383e3783e4b83e5c70b04c1b0ec3b04c130ec3b0ec7704c1704c3b04c5304c1b0ac386616b04c4304c6f04c6304c3f04c6365c8f0ec40b461d83611876118361d8fe1d8760987615846118ae0d876098761d850ca2ce098c60987e098de0987e098c6559561d8817c = true := by decide +kernel
theorem c120 : R 120 8 0x182639826098e60986609826138260b8e60b82e398262982619826198e653826083960b8263982e0982e0b82e8382629826198264f84e2b8263982e3982e4f82619c50e182e098362d8266384e098fe0b82e1382e0b8e60b82e399cadac130cc130cc7329c1304c13041c705c131cc1704c170dc1734c1317c130cc131cc7327c130cc1327c2715c131cc1705c130cc1304c1706c1314c7305c3705d0704c53661bf05c1306c83041bb09c1305c3709c3705c3705c3563619866098260839609830e387609856098660986609826098260d8260dbae1582619866098264f826198660988e098260d93e1d86611826098369b8260d8b61d82631c560984e098760836e138760985e098263182609852bce037e238264588e4f8260988e2393e2382609a6e178c60982609820d984e178c61642f0ec3b0ecc704c5f0ec106ec470ec2308c130ec5317c3b0e1b70ec2b06c3b0ec770ac2b0ec3b11c370ec4f04c2308c230ec134dc2f04c3b04c5315c13051b30ac2709c450e6098262d85e098b61b8261b826098b60985e09836098fe1b82617d3e1786e0986e0985e0985e0986e339264986e339264990621906326bb05c1304c5b04c1304c1f04c1705c1705c1304c3b45c1b19c1b4dc1b24c1b19c9324c1310c131926d82e118361184e238460d846118460d88e2b8460d8260b846138ce1392613926238ce13926139260d8814a = true := by decide +kernel
theorem c128 : R 128 8 0xc1304c2304c2306c3b04c131cc5f08c13081eb041e704c1b0ec570ac1704c170ec1076c1b19c1b19c1b24c1b24c6719c1b24c131034984e09840f388e338ce9ba6e338c83388082c2709c1309c270bc2717c1b09c7f09c2704c1b09c2477c1717c2709c2709c2f19c2f491c32cc2f60c2f18c2f26c2f102f985e098561785617858f18261385e178260985e1384e1b8261785e179164a37e3d91633910eb916219164d916205a3c61d826118ae2b8c6938c64fb063193620227be1d82e2782e0b8864b93e323a6219362022709c2f06c2709c2476c2706c2b15c3309c5705c2b05c4f0bc670bc674dcb30bc670b1cf0bc670bc40a061784e17b061786e2f85e443ae1385e178ae1785e1b9161b8560f82e17b061785e1b848e984e1785e1785e1639e1b85e0b826178be1785e1785e0f83e1785e0f85e0b85e0f86e2783e1b8ba58 = true := by decide +kernel
theorem c136 : R 136 8 0x304c1304c1314c1b0e1fb04c1314c1304c3b04c1b04c1304c530ec3b06c1304c1317d1078c1304c1b06c7325c7318c7327c431bcc712c53103858460d876083f6118461d8761d87615846118ae11876098761d8569988e098c609a4e098c60993e098c6639b61d88172c3b06c130ec3b04c1306c3b1fc3b0ec3b05c1b0ec1314c1306c2b0ed3311c1319c1349c107dc1327c1318cc736c3b102f98be15876158761d876098261b84e1b8be1d8560d88e1da260992e083e60993e098ce09880398961d8814ac1304c107dc13061f30ec3717c1304c1304c1304c1b0dc1b0dc2b04c1304c3304c3b0ac3304c1306d370dc1317c1304c538ac1309c3b04c270ec370bc1304c530dc131743982629826098a60987609836098262982609826298361c3de0982629826098a61d8760d826983be098760d836198e6338e64b8e64f8863798e258a6207830ec387bc2b0cc3b0ec3b13c330ec3308c3b0ec470ed3313c1b05c2704c4304d2704c9f04c6704c401bc4b0ec40b461384617836138ae11848f584613836138ae438560b8561384e0b82e178ce178ce9b966178ce178ce160d61788168 = true := by decide +kernel
theorem c144 : R 144 8 0x21315c3b15c2311c7b1ec9f24d5f1ecb310115876198461d87611876118461d8710787609846084161d88e18406098260993e098f6099660987e098de598961d87972c1b06c3b0e20f0ac1b09c1b04c1b0ac1b0ac230ac6b06c2706c7f04c4f17c1b0ec1b0420704c3b09c870ac1309c5b1ec5b1bcb324c5b0fcb312c7f0f3c105861038ae118560c3fe3d8f6599661f8de258789e80c2706c271fc2f09c2c7fc570ac2305c2b09c5709c2f1ec2f1ecb324c2f63c2f0fc2f2cc270f2698661986619866158260d86615826198661583643836198ae35866098be2d8660d82609866098262b84619826158563d856258e6498b6378a8558a61e78306c7f06c3b06c2b06c2706c131fc5b0ec1b1fc2706c7f04c1b0ac7f0ec2706c107bc1b09e1309c130ac270ac8716c6716d2472cb316c6331cdb0ac40f061d856158ee1585e15856098563b870fd8ee158761784e098563b8ee0985e1590e3f85eed85e098ee178ee41a48e38f6418ce418803b8963b881cc = true := by decide +kernel
theorem c152 : R 152 8 0xc1b06c8715c1b15c1b15c5706c230ac1b15c1b15c1b15c3306c330ac1b0bc2f15c2f15c2f0ac2f0bc2b0ac570ac5f15c570ac7b15c9350c6f15cb315cb30fc3cff611846ad856118ae118561185611866198a6298ae2b8b6158562b8be3d94e4996e379662587e1e4db0cc330cc330cc3311c3306c330cc1b0cc330cc1b1121f06c330cc1b1fc3311c3306c330cc47112170e20b06c1b1fc9f1fc7b21cb31ec6f21c4b0fc40f0623846238890f8361188e6188e2b90e11826238361987623889038763d8763d88e5988e5988e3d88e2587e2057b04c5304c1308c130ec1306c1304c5304c1314c1306c3886c1304c5304c7304c3b04c1304c334c21304c3b04c1b1cc9f1cc7b1cc9f1ec6f2cc4b14c40f06118461d8710d8461d846118761d826a78560d8262385609a661d8263d8263d8264f826498263d966258762057b11c3b08c4708c2311c2311c470ec2308c471121484c130cc471120311c3b27c3b1ec472cc4757c471ec472cc3f102e588e238890b88e23876118ae1188e2b88e158361c3fe1d8f61d8f623966239662391e238f61f88136 = true := by decide +kernel
theorem c160 : R 160 8 0x8bc1b06c3306c3309c1b0ac3305c130622b05c1b08c1b05c2728c270fc271e1b324c2763c2710c274a2918461185611856118460b8460b8461184611846158460b8661982e1182e35846158460d8660984619866098261582e3982e0b9460b896298f62d8ce0b8de0b971fec1b06c1b15c1b06c2709c1307c2707c1706c1b06c5709c1304c1b07c2707c1706c1b0bc2706c5715c1306c2315c1b04c130dc1309c2b09c1f09c1f04c1707c1b05c1f0743986619866198660d8660d8661185619866198360d90e0d86619856158660d8660d8660d8262b8ae43856138560d8563d8563d90e498ae378ae2587e2078306c1b08c1309c2b09c2b08c1b09c3304c570ac2704c1b06c1309c7b09c7b09c930bc6f0922709c4b06c3caa611846118461188e11826118461188e1184609c3611846118662243e098710d88ebd88e0987107826238a64f8a63d866598663d9662587e2070b04c131cc130ac2b0ac170ac170ac130ac1706c1704c1704c771dc3704c1704c2b0a22305c2708c5b05c2b15c2b1ac171ec1724c371bc2b2cc5b0fc2b0f3d584611ab6158462b846158461584619866298a62b8ae2d856158ae2f8f6539265b8de598961f87936 = true := by decide +kernel
theorem c168 : R 168 8 0xc470ec2f11c130ec471126094c270a22f092670f1c093c3c27191876198462b8a92d9461f87e4fabe1fa7e202326311c2c9725b11c1309c248aca30f2574dc8f0f13d2986e2382e1584e2187e3d88630496201308ac571524f09c1304c1f05c5715c2715c2709c130bc5b06c1f0bc1f05c4757c270bc5709c270bc5715c130bc5b06c5721c8f04c130b24b09c2709c2707c2709d8f09c2707c1f09c1707c1305c1f04c153b62388e158462388e1588e15846238892188e238ae0d836238661047e1385117871238761f8763d8766387621876361162461b0cc330cc3311c4490c1b0cc1b0cc330cc330cc1b0cc1b0cc871ac3306c330cc4711c1b0cc3306c3311c330623b06c7306c7f28c7f1bc7f1e1b724c7f10087123fd1f8e91c46e0b856084565187e3c4669b886378909e = true := by decide +kernel
theorem c176 : R 176 8 0x304c130cc1304c1306c330cc130c28b04c1306c5b06c13042870cc449ec1b0cc130ac131f2630923f04c130628f06c3f062770fc6f06c48dc51623bf9418413f88e0d836138491d9461e4e69b87e242cb0cc2304c2304c10a1c1308c2304c20a0c1306c1b08c130cc3315c2306c3306c3306c389723704c1b28c1b0fc1b2cc1b24c3f1bc1b12c1310385866084fe098360986619826098260d826084b60d9460d87e0d87e0d93e1f8de0d89609881229ec470cc2306c1b28c3f1ec9f4dc3f12c404560d8360d8313b8360986e098360d836424e60d8260986e1386e098360d8364f88e4f8ae0d8362b90e098362982e0b8260d86e1382e084ae0d856164660d8361b86e1b826278360c4da44c2308c2308c2308c2308c2311c2304c2308c2308c2308c230cc449ac1308c2308c2308c4711c1308c4708c130ec7f3025314c6314c3f14c7b14c4310c6c29c48ff62b866238893588e23866238661988e2b8ae2b88e2382e1982e139861d8861d87e1d8f61d8861d8c61d8805189168 = true := by decide +kernel
theorem c184 : R 184 8 0x30dc1704c1316c1f05c1f05c1f05c1708c1304c2706c1f05c2307c1705c2307c3707c1307c4f04c2b07c1f05c1f05c1f05c1f28c3f1ec3719c1f1bc1f25c1c2b3fd85611856118d60b8460b84615846438660b8460b8562f8560b82e279461f8f62f8ce278d94b89136c2308c3b0ec2308c3b0ec1353c3b0ac2306c5708c2b0427f0ac3b4cc3b04ca304c3f04c3f04c9f04c3f4fc4b0ec40b961d87611876118461d8461d8760987611846098361d856084f61da66158760993e0987e098f60993e0987e9f8961d8817cc1b06c1306c5309c1306c5307c2b04c130629306c2715c2b04c1b06c1b09ca309c3f09c930bc6f09c4b09d5f06c40b9609866098260986609821498360982e0d82e09826098ae0d836098261d8360b8360b8260d9460d87e0d926138de0d8917cc330cc330cc330ac3306c330cc130cc330cc2b06c870ac2b04c1b04c130cc3304c1315c570ac2b06c330cc2b28c2b12c7324c5b1bc572cc531039986619866198660d8660d8660d866198660d836438361986615856098ae1983619836098ae2b90e1584e15836159461587e439262b8de2b8961f881d6 = true := by decide +kernel
theorem c192 : R 192 8 0x304c1305c2304c1b05c1b05c2304c2b05c1304c5f0ec1708c1b05c1706ca306c3f06c7b06c9309c6f06c4306c48b460d8360d826098361383e0b8360d8362b84e0d826138b60983e1383e0b8360d85e138ae0d8361244e0983611826138a60986e0984e138560f84e098260f83e0d8262983e0d82a30c3b0ec230ec1b0ec230ec230ec3b04d4f06c3b08c230ec3b08c230ec470e28b0ac470e26b4cc2b11c3890c2709c10a8c130fc1072c130f0c7123998260b826098b61582e0f82e0f82e09826158360f82e0982e098460b8361b83e0983e0983e0f83e1582e0a53e0f83e0b82e3583e518b63d86e4983e378386182e1e82304c3304c2304c1314c2b04c1b04c1305c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c131fc2b21c1305c1b05c5b28c7324c5b1b0bb124258360d8360d8260f82e0d8361784e2b8260d8460d8ae2b8260d866098261b8261384e1584e1383e0982e0f83e0989e0f8360b84e5184e4985e3784e4b8485a7d304c3304c2304c1314c2b04c1b04c1305c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c131fc2b21c1305c1b05c5b28c7324c5b1b29b1242585611856118d60b8460b84615846438660b8460b8562f8560b82e279461f8f62f8ce278d85989136 = true := by decide +kernel
theorem c200 : R 200 8 0x304c1313c1313c13042bb04c10acc130dc3b04c1304c1707c3707c1307c3b0dc28aac3b04c1b25c1b0fc1b25c1b19c3f1bc1b12c131035d826098260982e0983e098261c54e1d8260d92e0d87e0d87e0d98e1f8de0d896098810eadc1313c28acc1b25c3f0fcf719c3f12c40456178be1785e178261385e1784e098261785957826178261585e1785e17916e787e3d916939167b9161f9164b85e205cb07c4f07c1ca9c2325c3f0fd273dc3f25c404661784e165595454e1784e3b83e2f85e0f8560f85e179164b87e3d9164d916339167b9161f85e204db04c5304c531cce704c1304c10a8c1704c7305c3705cd304c5f05c131cc131cc5339c131cc1314c1327c270ac131cc1705c131cc1304c170628f05c3704c531cc6304c531cd1499c1b20c1091c1704c170dc270dc1709c170dc171c5b5866198260982e0986619826198360982e0d82e09826098ae0d836198261d8360b8360b82e0d9460d87e0d926138de0d89186 = true := by decide +kernel
theorem c208 : R 208 8 0x30ac5711c5711c4711c230ac2308c1309c4715c3366c3b25c3b64c3b28c3b10c3b19c3b10ca31226d8760f89e0f8396057e4b8c6518c6c98865188096c2f0bc2cb12c30bc7707c5f0bc1f0bc2b07c2f0bc8b25ca31ec8b18c8b19c8b23c8b10c2f1025985e118ae178ae178595f8461385e178461185e118461785e179164b9463d9162191633916c991621916505530dc1704c1316c1f05c1f05c4f07c1704c1307c1b07c1707c171cc1f0dc1f04c1f0dc1f07c1707c1f05c1f07c1707c970fc7b0dc6707c6f07c4b05c40f06138be1d8761d8262f8261b84e0988e2f8461d8560d8895ba662388e09b9e0987e0987e09a4e0987e4b8961d88168c1305c1304c5b07c1707c1707c1704c1307c1b07c1306c171cc1f0dc1f04c1f0dc1f07c1707c1f05c1f07c1707c970fc3f0dc9307c6f07c4b05c40eb609826098b60985e0986e0b8261b8b6098215d8261656e1b8261b8263f85e0986e0985e1655e178261586e1b8b61b8ce1f8f61b98e1f8de1b8962d881e0 = true := by decide +kernel
theorem c216 : R 216 8 0x30dc10b6c1f05c1f05c1707c1705c1f05c1304c1f06c1f04c1f04c1f0dc1f04c3704c2b07c1f05c1f07c1f07c1f25ca328c3718c1f1bc1f12c17103ad86e0b82e0f82e0f82e0b83e0b82e0f82e098260f8360f82e0f82e0f86e0f8261b8261583e0f82e0f83e0f83e0f92e518f61b8ce0f8de0f8960f881d6c2f0dc4f0b2d7132d30bc2f07c170dc1f0bc1f07c2f0bc2f0bc8b42ca31ec8b18c8b19c8b10c8b12c2f102a9826098b61b89e098996b826098216782609826098260b83e1b83e0983e1d826158361c58e0d92e0d9460d9460d8ce218de0d89609881aec10b4c1304c1305c1307c3704c13042c306c9706c6306ca306c6310c6f06c4b04c40876178262659e0d92ec9946318ce218962020b11c5715c2f15c2f15c2f15c570bc570bc44b2c2f15c470bc270bc2f1dc2f0bc2f1dc2f0be5b0bc7742ca31ec7710c7719c7710ca31235d846118461184611846198896582611846118561188e1182611846278462388e098461984609876cc57e2992e298c62994629886218de51891c2 = true := by decide +kernel
theorem c224 : R 224 8 0xc1b092f709c2709c24bcc2709c1705c1315c170ac1709c2f18c2f262572cc2f19c2f23c2f18c2f1028184e1384e1184e1384e2f85e2f8361384e138260d84e125ce2f8561384e1384e1384e165de179e927abe17b06179561791e178819ac1305c1705c20b7d933d2eb57d832ac8f1011984e0d8497384e13859705be1384e0b89e0989e0b84e1385e4785e7b91e4785e47858e785e5585e205030dc1705c1f05c1f05c1707c1705c1f05c1304c1f06c1f05c1f05c1f0dc1f04c3704c2b07c1f05c1f07c1f07c1707c9728c7b0dc6707c6f07c4b05c40f062789e1d8761d8761589e0d83e2782627856158716988e1c596898268582631826518263182621946258762057b09c1306c5306c130ac1f04c18b6c1309c1f0ac1306c1f05c2725c2728c2719c2f1bc2712c2728c1b1029586e098a60f82e1582e0b83e0b826098560d83e0983e1b83e0982e1b8261583e0f83e1583e0f82e0f8962d9461b8ce0f8de0f9460b881ae = true := by decide +kernel
theorem c232 : R 232 8 0xc1b0931709c3309c2705c30c4c2709c3305c1304c5709c2705c1709c3315c570bc630bcf49ccb30bc670bc630bc4b0bc40c360982608626098260b82609826085e6198660d8c60d98e0d8c60d93e318c60d8960988118c3c2704c230cc3318cf4c2c9f19c6312c40456178261585e1585e1785e178261385e178260985e1660e1785e1b85e1785e17916e64ce4f9163391177916319107d85e2061b0e2fb05c1706c1718c3f0fc60bac603dc404660d8361b8360d831818360d8261260e125593042e125ee125ce122f8dcc0c1b042c4aa25cbf1d8b817831608581525f12c5e16e2e850 = true := by decide +kernel
theorem c240 : R 240 8 0xc30d0c1b0cc13042d4cf280cd1e86810c4161982608676098362d846198261866e0989e0d89e1182608646198260d8be0d8517f82e0b82e19836518364b836598364833e37836258262070b042d0cc32c9f31066108286098360865e09826098361982e085f60b8260d8c60d87e0d87e0d8c6318c60c20e0988118c1b06324ca2b4c7278c3194400c993831665618c640f23207e1631f0431b06c170ad930fc78c2d371bc8f101158263982609826138260b86e0982e39826098263982e0c62e0b8263982e098498782e0982e39826138497b82e1382e198660b8ce0b9893b966318c60b8962d881fe = true := by decide +kernel
theorem c248 : R 248 8 0x304c1304c1305c1305c1305c1704c130435305c1b21c1704c7305c1315c4705c1306c1315c5721c1715c1705c1718c1724c9324c5718c1724c5b103ad86e0b82e0f82e0f82e0b83e0b82e0f82e098260f8360f82e0f82e0f86e0f8261b8261583e0f82e0f83e0f82e0f928418f61b8ce0f8de0f8960f881d6c1305c1b05c2306c2304c2304c1b05c3308c3305c2b04c1b08c1306c1706c1304c1b28c1b25c1b57c1b24c271bc1b12c1b103218461184611856118460b8460b82e11856118460b8460b8661982e1582e118460b866098461982e09826298560b82e0b9460b896299662d9260b8de0b881eac1304c5b04c130dc24d3c3704c5b0dc1316c10d1c130b32b0dc130dc130bc130dc1316c2f0b3070dc2f0dc3705c371928f27c3719c6719c3446c5b103c18360d86e0d831a18360d8360d849a7849a45110f8498b848d58488a3730bc4f09c2cd233f133330bd470bc1f05c3707c3707c1f0bc2f1dc2f0bc8b42c3f1ec8b3dc8b19c8b1bc8b3dc2f102e5876098761d8260987629871a1871938260c6060868e085760850e08670d2296082210e = true := by decide +kernel
theorem c256 : R 256 8 0xc2308c2308c2b08c2305c2305c230ac2305c2308c2305c2308c2308c2306c3305c2308c2b0cc1305c2b05c1705c9705c3f14c3f16c9305c3f05c48eb6278561d8761d856278360f89e0f89e158561d88e1dc3999a66118468f826858261f8261f82693826379ee95876205cb0ec3b13c1b0ec3b0ec4f0cc2b0ac3b06c20cbc470ed3313c1b0ec3305c1704c6304c3f04c3f04c6304c604acdb0ec40be62f8561d8561d8761d8761d8262f8261b84e1b84e1d8560d8719588e1da2609b9e086b60993e098ce098c09207e1d8817cc3b0ec2708c3b0ec3b17c1317c1b0ec2b08c1b0831f17c230ec234cc470ec5f09c10d6c130fc131ec107dc131b12323c3b103218360f8260d8a60d8261582e0d83e09831ab84e0f856138260d8360d82e1392e1387e13926178de138961392e0d88172c1305c1304c5b0ac1707c1705c1f05c1304c2b06c1305c2307c3707c1305c1f0dc1f07c1f0ac1707c1705c1f12c5b12c3724c1f2ac1f12c1710399876098261d826085b6086ae08526086a60c29e08238aa = true := by decide +kernel
theorem c264 : R 264 8 0x309c2ce6c770ac2f05c2f05c2f0bc2322c230ac1f05c270b3970b39311c2b0bc18e3c2f0bc1317c130dc2f0bc2f07c1f07c2f0bc4b0bc2cdc61782e13859c58ee1585e1385e1b82e3b9163b85613859c385e13859c06fe0a6f1bb851b985e1385e17a360f86e3b8ee1783e1785e1785e166b9ccc1705c3705c2f0936f07c1707c1707c1705c3705c1707c1707c171cc14dac1f07c1707c1705c2cd9c1f05c730936305c1f05c1707c370bc3707c2cd7c1f05c171ac1f05c1513609826098260b8260b8261182e0b826098263982e0d90e0b8263982e098ae2382e09836098ae2b90e0b8260b82e0b8ce0b8ce499262b8ce0b9262d881e0c3304c1708c1306c1313c2304c2315c1b17c3b06c1706c4f08c1b10c1b25c1889c1b19c271bc1b12c1b0f2a986e09826098b60f82e0f82e0f82e098260f8360d82e118360b8460f86e0f8260f8260f82e0f82e0f83e0b83e4b87e3d86e3383e378381583e247330ec2b0ac770ac2f0ac2b04c2b0ac770ac3b1dc2b0ec2f09c130ec771dc130b34f1dc570ac2f76c2f04c7704c2f20dcca8c9f20c6720c604b0430ac40f061d8563b8561785609856158ee158763b8561d85e138261da1e3b8ee09859a58263b85efd85e3b8561582617c3e41b9e1f8f641a4e418de7ba5615881e0 = true := by decide +kernel
theorem c272 : R 272 8 0xc731cc5b1c4250841f05c7305c4b1cd3b1c3b705c7305ca506c3f1cc1768c70da40cfc3e4f6c7305c4b1c39716c14e1c4b05da36834982e0b86e0b85e1282e0f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0f9be0f82e39829b5859f7849eb82e1183e0c7560f82e0b85e1586e1583e1b83e167060f82e0b83e0b83e0a91309c2d04c2f05c2f05c230ac2f0bc1f05c2f05c2322c230ac270b40f0bc2709c470a3a312c2308c2f08c2f0ac2f0dc2b07c2f0dc5b07c2f0b40b0bc2f0bc2cfa60b84ed480e118462582e0a806107fe11841fc7e9f87de2383e0b8460b8460f8366d83e0b82e1384e227c1e9841cf8961072611846246f6259f6679f1b27ab043eb15c1b07c1709c2715c2f15c1b07c1709c1706c24f9c24f8c1b04c2306c279bc270dc5b11c1b0bc2f12c2709c1f09c1f05c2707c1705c27093ad8360d8360d86623889ef8ae0b836118ae0d84e0d8360d90e2b8362b82e0d846438d62b83619909ed8560c7ae23889e98ae0d8664384e0b836238562385613836126ee2b82e2b90e0a0261382e0d84613849b0a5305c14f3c1b0cc1b04c1b05c1706c1706c1b09c870cc1b04c18f2c1b0bc1b06c1f05c3305c2306c1f05c1706c2721c3306c1f06c470cc1b04c4b06c1b06c1b62c19046098260982609821e2781df83609836258260982638771db826087660d8260c75e0983608751d38260d8660a026098362582638741cf83619cde0983625821c78260c6e625836c5b1244 = true := by decide +kernel
theorem c280 : R 280 8 0xc270b45b04c5f0bc2f05c2f05c2f04c8b14c1309c2d15c2f07c1514c3b0444f0bc2f06c1304c2f0bc2f0bc2f0bc1f07c2f0bc48cd61385e118561785e0f82e11916118561385a1385ed585e0d88e1478e178461185e1185e158461b8560f86e0f85e17b8e1785e17859a4c2705c1705c1b09c2b07c1708c1708c2707c1705c2707c1705c2709c2f09c270bc2b0bc2b08c2708c2f09c270bc4b09c270ac2f0ac2306c2508c2709c47083c309c2b09c230ac2709c4b09c2709c253b6128961288e1385e1584e1185a2184e179361385e1287e1784e178521b95e138461784a168520f85e1282e16822027d1ef84e11859e677e178961385e147363585e1585e1785e17891c589617a766b85e9d859b6a7b05c170dc1b0bc250fc1f05c1708c1f05c1f05c170bc1707c170743b05c2307c171cc14edc1f05c1705c2d00c2721c1b08c1f063b309c4b05c2f0ac3708c1f0dc1f0bc4b07c1705c1f05c1f054c584e0f9161686e178460f82e1783e1783e1783e0f911ff85e2b83e0b85e1286617849d785e0f83e45846138461784e1784e179162585e0f83e1785e0f83a0d85e0f82e1783e1783a3ac1304c131cc131cc1304c270642f05c1305c7304c1304c7305c1305c3305c6b04c171cc131cc1316c131cc1705c131cc170cc1704c7305c1704c73093fb06c3304c171cc1309c1305c2712c171cc713b60b82e1b82e1784a1583e0b82e1983e0b82e3983e0b82e0d82e0b83e0b83e0b83e6f82e1983e0b82e0b859fb84e4382e1983e0b831e583e0b82e178ae1b8660f82e1b8b60f85e2583e0b82e0f82e0bb460f82a94 = true := by decide +kernel
theorem c288 : R 288 8 0x60b82a45836198361982e0b8360b8360d8361983619836138fe19826098360f82e0d8360f82e1982e198360f82e1982e1185e0d83e0d8660b8660d83e0b8660d8961d8260d836db8360d8360d8626cc2f04c130bc2f09c2f09c2f04c8b20c1309c2d20c2f09c2f2ec2f2247f09c2d1bc1118c2f09c2f09c130bc5b04c2f0bc2f12c2f0b45b0bc2f0bd1b0bc2f0bc9b0bc2f0a4398260f826099060983e0d83e0d83e0f82e0d83e0f82e09826098224385e138360f83e0b8360f83e0b8260983609836198263b836298261b8361783e0e03e0d8660f82e0b8d60d8560f89e0983e1783e1783e1783e1783ab2c1705c3705c2f0948307c1707c1705c7307c1705c7306c1705c1f05c1f05c1c07c1707c1705c7305c9b07c1707c4f05c730b4770946b05c1f05c171cc1f05c171cc2f0dc1f05c2f12c2d15c3716c1f05c176752984e0f916168fe178560f89e1783e1783e0f85e0f9123985e1583e0b85e128be1783e0f85e128f6458a61386e1784e179162585e1385e0f83e1783e1783e1785e0f83a0d83e0b82a3ac111dcb91cc1f05c1f05c1f0546704c4914d5326c385560a8de0f82e13836138361383e0b84e0b836128d62b836139761585e15832338361384e0f82e0d84e0d82e398260984e258760d83e1383e0b84e0f82e0d82e1184e0f82e1383e0b84e1384e4d84e138fe12a2a31836098360982e0d82e0d84e0d8260d9760d84a2f8260d83e0b8360982e398360f82e098361383609836098362489e098360db69a3 = true := by decide +kernel
theorem c296 : R 296 8 0x185e178261784e1784e178261385a5b85e1784e17b66179161f84e178261385e1784e1784e098261785e1695e1785a4f85e1785e6b85e17b961785e166d9eac1705c3705c2f094b707c1707c1705c3307c1705c3306c1705c2f05c1f05c1f5fc2d2cc1f05c1b07c1705c3307c1705c3307c3707c170b4ab0b49b0dc5b07c1705cbb07c1707c1707c1705369314b36cc3f07c1707c1f05c1f054a125ccf723644ae1782e1385a578ee1585e1385e1b82e3b84e169561785e4587e1294e0a9461784e1785e138ee0f82e3b86e1585e0f82e1b85e178ee0f82e3b85e1783e0b85e1785e17859ae89b09c2d27c1317c2f0bc170bc170bc1309c2d26c2f0bc1f0549704c270bc2f0bc1b04c2f17c130bc2f07c3713c3704c2b0bc2f07c1f0bc170bc2f103ad85e1784e1784e178261785e1784e1797617916eb84e1b84e169261785e1784e1784e1a9161785e178961785e9d85e1b8261785e6b85e1785e1585e17931eac1705c3705c2f0949307c1707c1705c3307c1705c330dc1705c1f05c1f05c1707c1705c3305ca707c1707d7f05c330b48f07c1706c1f05c170cc1f05c170cc1f0dc1f05c2f12c2f0ac3716c1f05c1767c1f05c1f05c1f05c17295a19767c91e0f83e0b83e0b83e098967d99e1d93096 = true := by decide +kernel
theorem c304 : R 304 8 0xc1705c3706c2f15c5707c1705c2307c1707c170dc1705c1f05c1f05c1708c1f05c73054cf07c1705c2f11c2721c1b08c27064cb07c170bc2b0dc2b0bc170dc1f0bc1707c170dc2b07c1f054b18261b8261b826099060d86e0d86e1b8560d86e1b85609822638260984e0d8361b86e158361b86e15826098360d86e0d8661b8560b8d60d86e0f89e099060d8260d866098ee0d8a6099061386e1386e1386e1386a9ec2f0bc2f09c3704c2f09c2f09c2d30c2f09c2f2ec3704c2f16c2f22dd709c2d2ec2f09c2f04c2f09c2f0bc2f12c3704c2f16c2f0bd3b0bc2f0bdcb0bc2f4ec2f0bc2c0343982e0b86e0b85e129860f82e0b8e60f82e0f82e0b8e60d82e0b83e0b83e0b82e3982e5d83e0b83f3382e3985a5f83e0b82e3983e0b8360f82e0b8e60f82e178960f85e17a761b8b60f82e0a01262c1705c3705c1304c5b07c1707c1705c2307c1705c230dc1705c1f05c1f05c1707c1705c2305c6b07c1707c4f05c2304c1307c1b07c1705c2307c1705c2307c3707c1704c2b0dc5f0dc2b07c1707c1707c1707c154f4bf2ec133ec1f05c1f04c1f05c4b04cfb72cf80113f2ec1b04c1b04c1706c1706c1b04c1b2ec1b06c2779c1306c1305c7306c1f05c1306c1305c1b04c1b12cfb04c1b06000bde0b82e09826118261182e0b8260b8260d86611826118260d8a6118260983e0d8260f82e1182e118260f82e1182e1182e0983e0b846098461b85619876098260d8360d8321c = true := by decide +kernel
theorem c312 : R 312 8 0x13ac1b0bc3b04c3709c2f04c3704c3b0eccd13c1b1215382e0b82609846098460b82e0983619846098460983629846098260f8260983e0b8460b8460983e0b8460b8460f8261182e118260f82e118661d8261d8360d8360c82314ce714c5314c2b14c1714c5f144e713c7d38c17144df05c530a4d705c5305ce714d3927c170ac5b10ce4aa6098260982609826298b27386e0986e0986e2f826118b6358260985e129a61b8262d86e2d82611826098a6178760d8261b8b6098461b8261b82e098561785e1b89e1782e09856148eb0ac2b0bc2b1dc2b1fc2938c770ac2f0ac130ac2b0cc2b29c3b094d31dc2b0bc2526c1313c2b0cc770e4db1dc2b0ec2f09c130ac3b0cc771dc1316c2f05c2f4ec2f04c4f1dc170a4cf0bc43054c58260982609826098a62c9be1b8261b8261b8be098462d8d6098262d8262d8261784a4d86e0b82611826098a6178761b8b60986e2d8261186e0986e0b8261585e1786e2f85e0b826158524ec1304c1304c5304c1306c1306c1304c5304c5304c1304c1314c1b0e4db04c1314c1304c3b04c1b05c130ec3b06c1304c5304cf925c130ec1310c50eb6098be1d8726b87619876198be13872698761d8760d866098261b84e1d86e2f866098461d84e0d876198260d9f60d8361c99621831a4 = true := by decide +kernel
theorem c320 : R 320 8 0x6158563b8563b856158463b8563f8528b82615826158ee158563b856158463b82e1585e12956098564187285856118ee1ca06169f6098561585e0b8ee15826158b6098ee098563b82e17859c098b04c1305c1305c130451304c3b04c3b04c1316c3705c130550f04c3b0450b04c1b0fc3b04c113dc130ec131fc130dc5b0ec1304c1305c1f0dc1307c170ec130ac130dc5f0ec1708c130ec130ec4929c40df515826098261d8261d822838261d822818260d87e1d8260982e0983e0b876098760b8e6098260987609876098362989251881bc6427f85a7d87e0982e0984e178527b8361d8360d891b82a705c1705c1b05c2f05c1f05c1714c1f05c1714c3705c1707c253cc1f13c1714c172ec1f05c1f41c1714c1f05c2d3ac1f05c1714c1f05c1714c1f05c1b0bcd70bc9b0bd3b0b45b07c2f0dc5b16c493660b82e0b86e0b826098b60f82e0f82e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e1b866098561b8be098560f82e0f82e0f82e0f82aa8c270b4f30bc2b0bc2b0bc170bc170bc2f09c2f26c2f22dd709c1f054ef0bc2f09c2f09c2f06c770bc2b0bc2f0bc2b0bc2f35c2f0bc2f0b45707c1f0bc170bc2f1241182e0d8260d8260d8360c9de0d8260d8a60984e398260d83e0b8260d8260b8a60d8260d8260b99e4d9f2298260989172 = true := by decide +kernel
theorem c328 : R 328 8 0x305c1704c1308c1308c1705c1306c3308c1308c1306c5308c1307c1708c1708c1307c1708c1708c1308c1308c330ec1304c1b06c1b0635d86e09826098560986e0b836098265d86e118261182609836098361b8260f82e118261583e098263b8360986e098560982186c1705c3704c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1705c1f13c1708c1304c2706c1f05c1f05c1308c2f0dc1f04c2b0dc5f0dc2b07c1f05c1f05c1f05c370ac292760b82e0982e098262d83e0b83e0b82e1183e0b82e1186e0b82e0f82e0f82e0b83e0b82e1182e3583e2783e2782e118260983e0d83e0b8261186e2d82e1183e1b83e0b8261582e3586e2f82e7386e1583e0b83e0b83e0b83e0ab1b05c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f17c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f0553d82e0b82609846098460b82e0982e0983619846098460983629846098260f8360983e0b8460b8460983e0b8460b8460983e0983e0b846098461b856198760984609836298260d8360d8324ec1316c1304c1304c5b04c2f04c3716c131fc3716c131fc1304c5b04c130dc2546c3716c131fc5945c3716c370fc131fc1144c130b4ff0dc5b04c7f0dc5b04c7f0bc130dc5b05ce70bc4b0b4af0bc430b3894561782e1385a8d85e1385e1385e1b82e1784e16956179161f84a8782a8385e1784e1784e1783e0b86e1785e1585e0f82e1785e0f82e1785e2585e1785e16709f4 = true := by decide +kernel
theorem c336 : R 336 8 0x305c130dc3304c1708c1308c1704c1705c3305c1305c1b0cc2304c2305c2304c2304c1304c2548c1304c1b04c1315c1b04c1b0cc2305c2b0cc2b04c3b06c1b05c1b0451f08c211860b82e1986619866198560b83e0b83e0b8661982e1982e1582e0b83e0b82e1582e0b86619856198660d8661586e0986e1986e0983e0f8561582e0b856147ab05c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1308c3716c1708c1f04c1f05c130ac3717c370ac1f05c1f05c1f05c1f0553d82e0b86e0b826098b60f82e0f82e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82a9ec1705c1304c2304c2305c1704c1704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2304c1f04c2304c230cc3b04c1306c1b06c18ff60b82e1b82e3b8561583e0b82e1183e0b83e0b82e1186e0b82e0f82e0f82e0b8460b8d60f82e0b83e2f83e2f82e118ee1d83e0b82e1183e0d83e0b82e1183e0b8ee1583e178262f86e2d83e0b83e0b83e2f89e0f82e0f82abcc1705c3705c770ac2b07c1705c2307c1707c1705c230dc1705c1f05c1f05c1f2bc1708c1f05c1707c5f05c2305c6b1dc3b09c2b05c2307c1b07c170ac231dc2b0dc2b07c3707c5f1dc5707c1707c1707c5f13c1f05c1f0557986e0b82609846098460986e0b8260b83619826099760983629826098360982609826098260f86e0983e0b8261b8560983e0b8261b85609876098260d8360d831fe = true := by decide +kernel
theorem c344 : R 344 8 0xc2b06c1b07c130655706c170ac2b06c2b09c130655307c1706c1707c1306c4306c1b0bc2704c2b14c3704c1953c1b04c2709c2707c270652b04c13083c1856158360d90e1585615856098362b8261583615856158561585619852a58261585615856158560d8260d8260d8ae09836098ee1585e178263b8561582e298360b82e3487305c170dc1b0bc2551c1f05c1708c1f05c1708c1f05c3705c1707c1707c1705c3305ca707c1705c33055430ac1705c2f11c5721c1b0cc5705c1b0cc2705c2f0ac370ac270cc370ac1f0bc1f05c170cc1f05c1f0553d82e0b86e09826098b60f82e0f82e0f82e0b8461b82e0b83e0b83e0b82e0f82e3982e5d83e0b82e1182a9f8260984e0d8361582e3986e0986e0986e2d8261583e0b8e60b8e6388c308c230ac230ac214ec1708c1708c2b0853705c2305c314cc171c52f0ac2321c314ac730cc2b05c2b05c70aa60b82e1b82e098262d83e0b83e0b82e1183e0b82e1186e080460f82e0f82e0b83e0b82e1182e3583e2783e2782e118260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b83e0b83e0b83e0aa7b05c1304c1308c1308c130402305c1b04c2304c2304c1949c2304c1304c1f05c1304c1b12c1304c2305c2304c1f05c330ec1304c1b06c1b0638582e0b86e0b826098b60f82e0f82e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e098460ca460b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82a9e = true := by decide +kernel
theorem c352 : R 352 8 0x304c5b04c1304c2f04c3716c130dc5b04c2304c1316c1304c370956f0dc1308c5b2ec3717c1308c5b1ac1316c115955b06c8704c230dc130dc1316c3717c1739c130ac2f0bc9b0dc5b0b5471653b04c230851582e0b86e09826098b60f82e0f82e0f82e0b8460982e0f82e0b83e0b8460b93609826138360d8560b8461b8261b8261b8b6098560f83e0b83e0b83e0b82a9b82e1184212c1705c3706c2f0956f07c1707c1707c1705c3306c1705c2705c1f05c3305c9b07c1705c3305ca70b56b0956306c270ac170cc2706c270bc2f0ac2f10c1f05c1f05c1f05c1f05c1550c170cc313160b82e1b826098262d83e0b83e0b82e1183e0b82e118260b82e0b8260b83e0b82e0f82e0b8460b8d609826138360caa614a960b8461b8261b866098561b8b6098560f82e0f82e0f82e0f82e0aa5e0b84610a2b05c170dc1304c1316c1f05c1f05c1f05c1708c3705c1704c1707c1705c1f05c2305c9b04c1309c1b06c2b05c230dc130dc130dc5b04c2b07c1f05c1f05c1f05c154fc1708c211860b82609826098460b82e08ad61182611826118261184e098360b82608abe0d846098260d8a61d9360988e09846118417cc5559c1f04c1f05c2706c2558c1f05c2705c1b09c870ac1709c1557c1b09c2f06c3704c3b0bc2709c9b07c5709c1709c2707c1707c1f05c5709c8706c18f560b822ad8361982e0b8360b8360d8660d8660d8660d866098260d8660b8660d84e138661d8860d8360d8360d866198617c = true := by decide +kernel
theorem c360 : R 360 8 0x305c1704c1704c1316c1f05c1f05c171cc1f05c171cc370458b07c1707c1705c1f05c171cc1561c1f05c1f0fc171cc1304c1f06c1f05c115fc1953c171cc1f0dc1f05c130ac3716c171cc1f05c1f05c1f05c1f0553d82e0b86e09826098b60f82e0f82e0b8460f82e0b8460982e0f82e0b83e0b838158260983e0d832c182e1183e0b8261183e1b83e0b8261586e2d86e1583e0b83e0b83e0b83e0a8c304c1704c1704c1708c1308c1308c1704c1160c3704c1314c1b05c2304c2304c1b14c2304c1307c1b04c1b04c1307c1b04c1314c230dc2b0cc3b0457f04c1306c1b06c1b08c211860b82e0982e098262d8560b83e0b82e0f82e1b826298560b8560b82e0f82e0b83e0f82e0982615836098a62d83e1b83e0982e1b8b61b83e0f83e1586e15851f4c1b06c1b0dc3709c1f09c1f09c1f09c1f07c4f06c1b0bc2709c5b07c1709c195ec1f13c2706c2706c2706c270dc1b20c2f0bc1f09c2f07c1d5dc2707c2f0ac1d5cc1f05c172ec1f05c1709c1f09c1f070294560b82e1b826098262d83e0b83e0b82e1183e0b82e1186e0b82e0982e0f82e0b83e0b82e1182e3583e0b8381582e118260983e0d8362582e1183e0b8261183e1b83e0b8261586e2d86e1583e0b83e0b83e0b83e0aa7b05c170dc1304c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c171cc172ec1f05c1d5cc171cc1304c2706c1b12c171cc1f05c1147c370dc1f05c130ac3716c370ac1f05c171cc1f05c1f0553d82e0b8260984e098360b82609826098260d886118260d8460984627846098462b836118be1d8360b836098461184172 = true := by decide +kernel
theorem c368 : R 368 8 0xc17065ab06c3305c1706c1706c1b0cc1b0cc1b0cc1b0cc2f06c270cc170cc1705c3306c330ec1306c1b06c1b06c330cc30c360b82e1b8361784ad383e0b83e0b83e0b82e1186e0b82e0f82e0f82e0b83e0b8660b9760f89e0b8660b94e16b2e1382e0d84e0b8660f82e0d8661386e0f85e178be1b8560f82e0f82e0f82e0f82e0a0260b86618a7ad183617836238760984e178562588e0cb3e1d826a8740b3b3623876098260d83619836198260988acb84625876a8738bdc1705c1305c1304c5b07c1707c1705c2307c1705c230dc1164c1f05c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1704c230655705c2307c3707c1704c2b0dc5f0dc2b07c1707c1707c1707c154f60d8360983e09832c98360984e0d8260cb060d84ac78260d826158a60d826158260d8260f8260cb160d8261384e0f84e1384e09826106bb05c1704c1704c1316c1f05c1f05c1708c171ac1f05c1708c370458307c1707c1705c1f05c1f04c1307c1b065531654b05c2307c3707c1704c2b055870dc5b0dc2b07c1707c1707c1707c1705c23084ed82e0b86e0b826098b60f82e0f82e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e0b8460b8d60f82e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82a9e = true := by decide +kernel
theorem c376 : R 376 8 0x2f384e09c964d88af188e0984aeebaae6b8e2388ae19761cb7e1f88ad98262d8262586e2d88e13932d585ad388e09842d184e0d89622ab62388e249fe25872749ae21aa25d8964d999e68c1de98705c1977c1b0cc1b0cc1b0cc1b0cc1b095db0cc2f06c1b09c4b0cc170cc1b07c170cc1b0cc1705c1b0cc1b0cc1b12c3b04c1b06db706c1b06c18ee3ad82e0b86e0d85e12bae0f82e0f82e0b8660f82e0b8661782e0f82e0b8660b94e0f82e0eba60b86616b360f82e0d84e2582e1983e0b8361983e1b83e0b85e2585a6986e2d83e0b82ecf83e0b83e0b83e0b829daa5305c1173c1b0cc1b0cc1305c1b05c1b06c1b0cc1b0cc1b095cb0cc1304c1b06c4b0cc170cc1b07c170cc1308c1705c1b0cc1b0cc1b12c3b04c1b06db706c1b06c18ec42582e0ab8e0d8660d8660b82e0d82e0d8360d8660d8660d84ee1866178360d83e0b8660b8660d83e0b8660b8660b82e0d8660d8660d8961d8260d836db8360d8360c79212c17055c306c3306c3305c1706c1706c1b06c1b09c7f04c1306c1f05c3305c3306c1f05c3305c2305c1706c3306c33064fb0ec1306c1b2ec1b06c1b063a8f560f83adf84e0d84e0d8360d84e1383e0d83e0b84e1783e0d83e0b84e0d84add83e0f84e0d84e0d83613896098361384ee184e1384e128be1384adb8360d861f4b660d85e0d88e1d82e0984e178560cb5e1d826a8748a9 = true := by decide +kernel
theorem c384 : R 384 8 0x182e0b86e09826098b60f82e0f82e0b83e0b82e1186e0b82e0f82e0f82e0b83e0b8460b8d60f89e0b846098260f8360d82e1183e0b8261183e1b86e098561b8be098560f83e0b83e0b83e0b82e1184276c2f0bc3704c2f15c2f15c2f09c2d7ec3704c2f16c2f15c2f15c7722c7715d7309c1b0bc4559c270dc130bc2f0bc4b1dc2f0ac2f0bc2f0bc9b0bc2f35c2f0bc2f46c2f04c2b0bc3716c2f0b5f13160b82e1b82e1784afd83e0b83e0b82e1983e0b82e198360b82e0f82e0f82e0b8660b94e0f82e0fafe0b866b8bee0f82e0d86612ac60b8660f85e0f82e17896178561b8b60f82e0bb3e0f82e0f82e0f82e0abda94c1705c3705c1304c5b07c1707c1705c2307c1705c2304c1705c1f05c1f05c1707c1705c2305c6b07c1707d7f05c2304c1307c1b07c1705c2307c1705c2307c3707c1704c2b0dc5f0dc2b07c1707c1707c1707c154f5f704c470ec1f05c1f05c4557c4b0ec9b33d530ec117a16782e0b86e0b85e12be60f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0f95e0b8460f82e3982af783e0b82eb8bd61390e0b8460f8363983e0b836178561b8560f86e0f85e2583e0b82e3583e0b83e0b82e0f82e0f82ab2c2f11c3b04c1304c270bc2b06dc70ec13543c44b60d82e0b8360d8660d866098262588e2188e1388e1d8260983613846258762478104 = true := by decide +kernel
theorem c392 : R 392 8 0x182609826098261182611826098230b86611826118260d8a61185e098261b8b611826118261b8b611826118260982611826118661d826258260d8a61daa64d99a0282305c1304c1304c2304c2304c170459b04c2304c2304c1986c2307c1304c1b36c2305c2304c1f05c2304c2304c1304c2304c230cc3b04c4b04c1b14c3b54c9b334010460b82e098262399e1182e0b88e238762382e0b8660b86625876a87f0dcc1709da985c4b11c4311c1705d7166d53114b326ccd84c3f1160707c1706cdb07c1711c170c5ff07c1711c170cc27095f712c455ac4711c4941c4b0e4ed36c43544bf12c9b333f51d3f12760b8260982609846098460b82e08966098362983e098260f82e1182e118260f82e1182e118260982611826118661d822818260d8a61d976d9881f675b07c3706c1b06c1306c130bc1b06c2707c1307c1706c2707c1307c1709c1b0dc3706c1306c1304c1b04c1b12c1309c7304ccf26cf91c60f0660b04c13083d581c1311c3b05c1f05c1f05c4b0ec9b33d530ec118015382e0982609826098460b82e08bfe11826118261183e098361182e1182609846098461d826258260d8a61d9360988e1184186 = true := by decide +kernel
theorem c400 : R 400 7 0x18360f8361b86e1383e1383e0f89e1383e0f89e1383e0f82e0d8361784e1383e0f82e1383e0f82e1383e0cc6e138361383e0d9061386e0d86e1383e0d86e1783e0f82e1783e1783e0f82e0b97262c3705c831663307c1707c4b05c6b0762f05c6b2060b9c62b07c4b05c9b0757705c3f07c3707cb720c4b0dc5f0dc3f07e3b05c9b07d7f07418e16098b6098260985e0986e2d8261186e2d82611826098b6098262d86e12c4e1b866098462d9761b8be1b8be09846b8b460d896098461b8b6098461b85e1b866098562cc461b8be0b9ce0985617a3617936179ae16822a8c1705c1305c1304c5b07c1707c1705c2307c1705c230dc1705c1f05c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1704c230dc5b05c2307c1307c1704c2b0dc5f0dc2b07c1707c1707c1707c154f60b82e1b826098262d83e0b83e0b82e1183e0b82e118260b82e0982e0f82e0b83e0b82e1182e3583e2f83e2f82e118260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b83e0b83e0b83e0aa7b09c2d89c2f05c2f05c2f15c2f15c2f07c170bc170bc270bc9b0bc8b0fc2709c275cc4b09c2f11c2f0bc770bc1f0dc2f07c170bc2d87c770bc2b0bc3716c2f0bd1b0bc2f0bc2d03475856158ee158ee15856118ee158fe14c4609856098563b856158ee1585611856358ee1582612c3e099061587625856118ee1d8feb8b3e098561d8ee158ee1585e0b85e2d826278be0985e0989e3b85e168128a = true := by decide +kernel
theorem c407 : R 407 7 0x18260982e0b82609846098460b8260b82e0982e1b82609826098360d8660d86611826118260d8a611826118260983e0d8260f82e1182e118260f82e1182e11826098460b8460983e0b84619876098260d8360d8329ec1705c1705c3705c1304c5b07c1707c1705c2307c1705c230dc3705c1707c1f05c1707c1f05c1707c1707cb705c7305cbb07c4f07c4f05c7305c6b04c1309c1b07c1705c2307c1705c2307c3707c1704c2b0dc5f0dc2b07c1705c7307c1707c158160d86e4586e1386e1b8be1386e1b8be1386e1b8361b83644b7e1386e1b8b61386e1b8b6138332184e0d84e1b8364186e2584e1b83e838364184e0d916259164d916eb9123f84e44c761ac661b8b62d8d280c1b07c1f06c370dc2707c272fc1f13c2707c1f06c1b0bc2709c1f09c1f07c1709c1b10c2706c2706c270dc1b20c2706c2f0bc1f09c1f0bc2b09c2f07c1d8bc1f13c4f07c1705c2707c27074b183e0f8360d8260d8260d8260d8361784e0d84e0f8260f82e0d84e0f8260f82e0d8360983e0b8361383e098361383609826098360984e1384e13836138331b8260984212c1304c1304c130464306c1306c4b04c2306c4304c2304c1309c196ec1b12c1308c171ac198fc1c0ac1308c1320c1309c1b06c4b04c2305c9b0657b07c4f04c2306c1306c3304c4b06c5304c4309c4b09c9b09dc3094795961383e4585b1d85e0f85e0f83e0b85e0f83e0b85e0f83e0b9130785e12b761783e12b6e1783e0f82e1783e0f82e1784e1783e1386e1783e45896458ee1386e1783e0f82e0b94e1783e0fafe1783e1783e0fc761783e0f9361783e0f89e1783e0e8330c = true := by decide +kernel
theorem c414 : R 414 7 0x60b82e1b82e3b8561583e0b82e1183e0b83e0b82e1b82e0b83e0b83e0b83e5782e1183e0b86e0b83e2f82e0b8ee1d83e0b82e1183e0d83e0b82e3b8561b8560f86e0f8ee2b83e0b83e0b83e2f89e0f82e0ea2b09c1309c2709c1b09c1b04c2704c1309c3716c1b09c8709c2f35c1b04c230bc270bc2709c2f15c2f15c1b09c870ac2f0ac1b09c8709c2709c1b09c1b15c2709c4b0ac271fc2709c2712c2709c270942d4061385e178ae178ae1783e0b85e2b85e2b85e4587e2bb56178361785e1385e1385e178ee1783e1b85e0f82e1785ee38ee178561786e2d85e17a361785e1785a127fb09c1705c1706c2707c1709c1f05c1b05c3309c1f05c1b05c3309c270bc2709c2f0bc2709c2f12c1b09c8709c2f10c1b09c8709c2706c2721c270bc3f06c2709c2706c2706c5709c2712c2b09c7f09c2709c4b09c2709c250858d84b2b84b2984e1784e179361390e16c9e1390eb984aeb85e1385e8d84e4296e4d85e6ac961f84e4385b12c2e16bf2e385e2584e4d85ab784e2185e1785e2b85e24a362585e149e27185e2185e8c9862585e4d85e6b85a149020eb4309c1f22c2d92c2f07c2f07c1f05c2f07c1f05c2f07c8984c2f07c270bc1f07c170bc1f07c170bc2591c2f09c2f07c8b12c8b75c270dc2f09c2f07c1f5fc2f07c2f07c2f07c1f13c2f0bc1f0701f07c1705ca54a6098b6098260985e0986e2d8261186e2d82611826098b6098261784a5b86e2d86e2f8262d82616b861b8b6098461b8b6098461b8261b866098562ca2e1b8b60a9be098561797617b66178861682a6c = true := by decide +kernel
theorem c421 : R 421 8 0x304c5b04c1304c2f04c3716c1308c3716c1308c1316c130bc2575c3716c1308c5b1ac3716c3599c1308c1316c130b5cf06c4b04c230dc5b04c230dc130dc3304c2b16c4b0dc5b054e704c2b0bd1b0bc9b0bcd70b43d5460b82e0b82e1b826098262d83e0b83e0b83e0b82e118264182e0b83e0f82e0b83e0f82e1182e358260983e0d8360b8460f82e098460f86e0f8261b8b61b8560f83e0b83e0b83e0b82b3982e118426cc1b06c1b0dc3709c1f09c1f07c1709c1f07c1709c1f06c1b0bc2709c4b07c1709c1f0652709c1808c2706c2707c1b20c270dc1b0dc2706c2f07c2f07c2f07c2f07c270bc1f0766f07c1705c693161acd6418b33383e0b83e0b83e0b9030d83ae4b1e0b9360ec7e2183e1b83e4186e1b83e0f9360f83b30cbb2d82e358d17cc1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c3704c5b07c1307c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f055518260b82e09826118261182e0b8260b86e098260d86611826118260d8a6118260983e0d8260f82e1182e118260f82e1182e11826098460984619876098260d8360d83212c2b0ac2b04c2b04c2b0ac231dc2b0ac370ac370ac130ac2b04c2b0ac230ac6b0dc2b17c3704c5b0dc4f0dc4f0ac130ac2b08c770ec3704c370ac2b0dc171dc2b0dc1704c5b0dc4f13c3704c1313c130dc371652982e0b82609846098460b82e0982e1b8260d86611826118260d8a6118260983e0d8260f82e1182e118260f82e1182e1182e098460984619876098260d8360d831fe = true := by decide +kernel
theorem c429 : R 429 7 0x60b82e1b82e098262d83e0b83e0b82e1183e0b82e1186e0b82e0f82e0f82e0b83e0b82e1182e3583e0b83e2782e118260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2d86e1583e0b83e0b83e0b83e0aa7b05c170dc1304c2304c2304c1b10c2305c1704c1704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2307c1307c1708c1308c370ac330ec1304c1b06c1b0649d82e0b86e0b826098b60f82e0f82e0b8e60b8d60f82e0f8860b8e61b82e0b83e0b83e0b82e0f82e0b8e60b9760f82e0f87e0b8e6098260f8360f82e0b8e60f82e0b8e60f86e0f82e098561b8b60b8e60f82e0f82e0f82e0f82ac6c1704c3705c1305c1304c2304c2304c3705c1305c1b0cc2304c2304c1b14c2304c1308c1708c1307c1708c1304c1f06c1307c1708c1708c1307c1708c1708c330ec1304c1b06c1b0648982e0b86e0b826098b60f82e0f82e0b8460f82e0b8461b8233d83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82a9ec1705c1705c3704c1304c5b07c1707c1707c1705c230dc3705c1707c1f05c1707c1f05c1707c1f05c2305c6b07c4f07c4f05c2305c6b04c1307c1b06c1708c1f05c1308c1f0dc1f04c3717c370ac1f07c1707c1707c170567705c23085c98260b8260983e098260d8961182e118260f82e1182611826098260982611826118260d8861183609846098460983335846098460984619876098260d8360d831fe = true := by decide +kernel
theorem c436 : R 436 7 0x18260985e0986e2d8261186e2d8261182608d1e098261b84b4586e19826118b63586e2f86e2f826118262d82616bce1b8b6098461b8b6098461b8261b866098562d8961b8be0b9ce0985617a3617936179ae168929ec1304c1304c2304c2304c1304c13166530cc2304c2304c1b14c2304c1392c130dc5b08c1308c1308c1304c5b04c3709c130dc5b08c1308c130dc5b08c1308c330ec1312c1306c530ec4b26c41114d985e0985e178ae178ae1785e1b84e16d0e178ae178ae3b9163b8ae1785e1ad061784e1784e0986e0985e1785e258ee178561785e17a361785e1785a2185e1b8b61785e4d85e179ae178261496304c5b04c1304c5b0bc130dc3704c2304c1316c1304c370964f0dc1316c3717c3717c1308c1316c130b5e30dc5b04c3716c1308c3704c3704c2b16c4b0dc5f05ce704c2b0bc2f26c2f35c2d9fc1308c214060b82e1b82e098262d83e0b83e0b82e1183e0b82e1186e0b82e0f82e0f82e0b83e0b82e1182e3583e0b83ebf82e118260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b83e0b83e0b83e0aa7b05c170dc1304c2304c2305c1704c1704c1b0cc2304c2304c1b14c2304c1307c1b04c1f05c2305c2304c1f05c2305c2307c1308c1308c330ec1304c1b06c1b063fd82e0b86e0b8ee158560f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0f95e0b8460f82e0b83e0b82e3b8760f82e0b8460f8360f82e0b8ee1586e1583e1b83e3b8ae0f82e0f82e0f82e0b83e0b83a76 = true := by decide +kernel
theorem c443 : R 443 8 0xc1705c1304c1304c2304c2305c1305c1704c1307c1b04c1f05c2305c2304c1f05c2305c2304c1304c1b0cc2304c2304c1b14c2304c2304c230cc3b04c1306c1b06c190960b82e0b86e0b826098b60f82e0f82e1183e0b82e1186e0b82e0f82e0f82e0b83e0b8460b8d60f89e0f89e0b846098260f8360f82e0f82e0b8460f86e0f8261b8be1b8560f83e0b83e0b83e0b82e1184280c1705c3704c1304c5b07c1707c1705c2307c1705c230dc1705c1305c1f05c1707c1705c2305c6b07c170769705c2304c1307c1b06c4b05c2307c1704c2307c3707c1704c2b0dc5b0dc2b07c1707c1707c1707c154f60b82e1b82e098262d83e0b83e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e1182e3583e2782e118260983e0d83e0b8460f82e0b8460f86e0f82e0986e2f8261583e0f82e0f82e0f82e0b846109db05c170dc1304c2304c2305c1704c1b0cc2304c2304c1b14c2304c1307c1304c1f05c2305c2304c1f05c2305c2307c1308c1308c330ec1304c1b06c1b063d582e0b82e1b82e098262d83e0b83e0b82e1183e0b82e1186e08d260f8260f82e0b83e0b82e1182e3583e2783e2782e118260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b83e0b83e0b83e0aaa305c130dc1704c1704c1308c1308c130dc1704c1706c3308c1308c1306c5308c1306c1307c1708c1308c1708c1304c1f05c1307c1708c1708c1307c1708c1708c330ec1304c1b06c1b0649d82e0b86e0b82e098262d83e0b83e0f82e1183e0b82e1182e3586e0b82e0f82e0f82e0b83e0b82e0f89e0f89e0b846098260f8360f82e0b83e0b82e1183e1b86e098561b8be098560f83e0b83e0b83e0b82e118429e = true := by decide +kernel
theorem c451 : R 451 8 0x305c170dc170bc25b6c1f05c1f05c1707c4f05c3306c1705c1f05c1f05c1705c1f13c1f13c170cc2dadc1f05c1b07c1705c1f05c170cc1f0dc1f0bc8f07c170dc5b07c1705c1f07c170500b07c17054ed82e0b86e0b85e12dae0f82e0f82e0b83e2f82e1186e0b82e0f82e0f82e0b82e0f82e0f89e0b86616d660f82e0d83e0b82e0f82e0b8660f86e0f85b5183e0b86e1583e0b82e0f83e0b82e0f82e0a9b309c1f22c2db4c2f07c2f07c1f0bc1f07c4f0bc1f226af0bc1f09c2f07c1f0bc1f07c170bc25b3c2f09c2f22c8f0bc1f09c370bc270bc1f07c2f0bc1f07c2f07c1db2c2f07c1f0bc1f07c4d2c61385b6385e0b85e0b85e098561783e0b85e0b85e17826458a61384e13ae6478262385e098460f86e0f85e16d860983e2785e1b8b61785e1785e17859e0c1709d81afc8f04c2305c15ae6b5acc11abc5311cff07c1706e8b07c1705c1307c1708c1708c2709cff23c1311c8da6c8f04c2354cfc01cff54d50eb60b82b558360d8660b82e0d82e0d8360d836138fe1985e0d8360f82e0b8360f82e1982e118360f8360d8661b86647836098360d8360c0060d831ccc1705c3704c1304c5b0ac1707c1707c4f05c230dc1705c2b05c2b05c1707c1705c1f13c1708c171ac1304c2b06c1b05c370dc1f04c1f13c130ac1f07c2b05c1404c1f05c151361782e1385b5385e138261585e1b82e1785e1385b518264590612d3e0ad361785e138261385e0f82e1b8260f8be3b86e1585e0f8263b83e0b85e1785e1785e1785a08 = true := by decide +kernel
theorem c459 : R 459 8 0x61785e1385e1784e1785e1385b8385e1785e4587e1385e1784e1785e1784e1785e1785b7f85e1785e1785e166de1785e9c61b05c170dc170bc25c1c1f05c1f05c1707c1705c3306c1705c2f05c1f05c1f13c2dc0c1f05c1b07c1705c1f05c170cc1f0dc1f0b6fb07c170dc5b07c1705c1f07c170536b07c1705475c0c3f07c1707c1f07c15bc3673e0db85e1385b7f85e1385e1385e1784e16df61785e4587e12deb7985e1385e1784e1783e0b85e1783e1785e1b8b61783e0b85e1785e0f82e17859ae73309c2f0bc130ac2f07c170bc2f04c8b14c5760c2f06c2f0bc1309c2f04c2307c3707c2f0be8f04c1f13c230dc2b0bc2f0bc2f0bc2cd261382e0b82e0d84e0f82e1383e0b82e1383e0b8460b8461384e1784e1385e1784e1385e4784e2f85e2f846138461384e138be178be0d84e1384e098361384e478be1584e1384e1384e1293b096ef096eb09c2f09c2f26c270b6e709c230bc25b8c2f09c2f096db0bc25b5c2f176d317c2721c2db16bf0bcfdaac2f23c270bc5b09c430bc2f0bc2f236a723c2f17c2f0ac2f46cff0bc2c03cff0bd1b4651582e0b86e0d85e12dc60f82e0f82e0b83e2782e1185e0b83e0b82e0b83e0b82e0b83e0b83b6f82e1985b5d83e0b8361391e0b83e0b8361983e1b83e1791e0f82e1b8560f82e0b83e0f82e0b83e0b82a76 = true := by decide +kernel
theorem c467 : R 467 8 0x1d0c2704c2704c2310c3f18c3f18c6323c4045e0ce7b9ce6b98e5e138e61982b958360ce3e23826218861f87e318c61f87e318c37991e218812cc2706c25c9c2709c25c871f05c2705c1709c2f10c2f0fc3f1ec2f18c2f19c2f23c2f10231c6c270971704c430fc3f0fc6319c8f101038260984e3984e1384b898261382e0b85e2185e1f87e3d85e3185e3385e4785e2041309c2709c1b0970f09c2709c1b09c2709c270bc630bc3f0fc7b0bc630bcff0bdcb0bc408c60982609826138338782e0982e09826098e61382612e160b8e60982e398260b84e0b84e0b8860ba161f8f6318ce0b9760b88190e160b82e2187e3187e319fee58806d = true := by decide +kernel
theorem c475 : R 475 8 0x306c1b06c271cc1305c1b06c2706c1b09c1b09c1b09c1b06c1b0677306c1b04c2719c2710c270fc3f1ec2718c2723c271030d84e138361384e0d84e12ede12e86138ae138461384e0b84e1384e1385e3185e1f87e3d85e3185e3185e4785e205a3067970679306c25e3c1b09c3706c2706c270678b09c1b09c19e1c2706781df76b06c2706c25c971b09c8709c271cc2718c670fc3f0fc7b18c61bfc8f10c40fa61383612f161384e1384bb3833b0e76138ae0b8461382e0982e178861787e1f87e178c6178ce1791e1788154c2706c25e1c2704c25d673709c2709c171cc2705c1305c2f10c2f42c3f1ec2f18c2f19c2dbec2f1028184e0d84bc184e0984baae661384e0b8a61382e0b82e178861787e1f8f6178c6178ce1791e1788136c25dfc1b09c1306c45c4c2709c430fc3f1877b19c8f1016983612eebb8edbb5833b2ec3aeeb3ab8360983390e2ba984e3982ba782e218861f87e1f87ba4e8e318cb7b91e2188172 = true := by decide +kernel
theorem c483 : R 483 8 0x6098260982613833e982e0982e0982608f9e0b8260b8263982e098e3a8e5e0b8260b8e60982e0982e398260b8860b87e1f87e318c60b91e0b881ccc1705c1b05c2f097cb07c1707c1707c1707c4305c37067c707c1707c170cc15f0c1f05c1707c1f057bdeec1f06c3307c1706c2705c2b07c3707c370bc570dc5b07c1705c1f05c1f0548984e1384e0d84e0d84e1583612f6e1384e0d84bd8f5e138361384e0d8561584e1384e178ce1787e1f8f6178c616d4e17886169599ac270cc1b097b709c130cc25eac31e7c2709c2705c7304c1305c2709c2f10c2f42c3f1ec2f18c2f19c2f10c2d2a2d184e0d84bd984e0982e2b84e1384bd2f361384e2b82e1184e0b8260b85e2185e4b87e3d85e3185e3385b5185e205a3057af09c15ea7a706c1b05c1704c1705c2710c3f0f7a31969f104a46e79de6c1705c430fc630fc61a6c41280ef8361384e1384e12e7e1384e138e60b82e178861787e1f8f617886178ce1791e178810e = true := by decide +kernel
theorem c491 : R 491 8 0x311c15c7c430fc630fc633fc43260dd84e2384e2b8361384b8d8c61f87e1f8c3558864c28309c2709c27097ef06c25fac27097e711c2709c25f7c2709c2f18c2f0fc3f0fc2f18c2f23c2f10c2df2295fbc1706c3306c3306c1b11c33067db067cf05c1b09c4309c3f09c3f18c6709c8f09c43097c495e198661986613833f582e1982e19866198661984e1988e2382e198660b8260b84e3982e3982e0b8860ba163f87e318ce0b8860af81a4fce0b88e0b88e2382e08fae2187e1f8cbf191e20f78a9c470572f10c3f18c3f18c8f107b83761384e0d83612fbbed82e0984e12fae0ae5e1382e1382e0b8260b826178861787e1f87e178c6178c61791e1788168 = true := by decide +kernel
theorem c499 : R 499 8 0x30cc1b11c4706c3311c4711c170cc3311c170cc3306c1b11c45e770b0ec430ed0b0ec630ec3f0ec630ec412cc98b462382e1982e0ae662187e3187e30d6e219308cc4705c2305c15e6c4325c630fc61acc436c11988e1182b958861f8c61f8c67f8864c1e311c230572f10c3f18c3f18e8b107f03c60b82e0982e09826298560b83e0b83e2782e11826098a61582e1582e0b83e0b82e0f89e0f89e0b84609826158360b83e0982e0982e1583e0983e098262f86e1583e0f83e278560b83e0b83e0a98b06c1b08c2306c1b21c1b06c1b06c2b08c2306c1b11c1b06c2718c270fc270fc3b1ec2718c2710c272629584e1384e138361390e1384ea38361384e12e4e1384e178c61787e1f8f6178c6179fe178861793136 = true := by decide +kernel
theorem c507 : R 507 8 0xc1b0980b15c3309c3309c2705c3309c3306c1b11c4705c1305c2709c2f10c2f42c3b1ec2f19c2dffc2f10c2f262d184e0d84c0384e1384e12fae0d82ea384e2b82e1184e0b82e178861787e1f8f617936178ce16d86178814ac270b80304c5f0bc2f22c4305c2f04c270b7ff0bc2f07c8b07c1709c2704c275c7e310c4704c130bc2f0bc1f04c1707c1305c2f0bc1f07c1f0bc170b3c188bfd8861f8c61f886c18864c19311c2b08c270974318c3f18c3f186bf10c984660b82e0afee2187e3187e3191e2188078c4708c2305c19cec430fc630fc61aec432611982e1982e0ae6e21a163187e30e062193082 = true := by decide +kernel
theorem c515 : R 515 8 0xc2709c1706c25e3c2705c1309c2735c15fdc2705c1705c1305c130bc430bc3f0fc7b0bc630bc630bc8f0bc40af6098260982613833c782e0982e09826098e60b8260b8263982e098e40901e0b8260b8e60982e0982e0982e2182e1f87e3d8c63382e4782e2070b09c2708c2709c2b06c2721c2709c2709c2708c1b097ef0ac2b09c25e2c2709c2f18c2f0fc3f0fc2f18c2db8c2f10c2f2630d84e138361384e1384e0d84e1384e2b84e12f0e1384e178c617a161f8f6178c616e0e178861793136c1b21c1b11c1b15c1b09c1b11c1b21c5706c2602c4715c8711c25fac1b15c5709c25edc25c3c270ac630ad0b0fc7b0ac630ac412dc98d761384e0d84e138ae0d84e4384e1384e138361384e2b8ae1384bc184e1385e3185e1f87e3d85e3185b6d85e2185e4c5cb09c2708c2709c2b06c2721c2709c2709c1b09c270ac2b09c25ecc2709c2f18c2f25c3f1ec2f18c2db5c2f10c2f6c2e584e138461384e138560d84c0584e138460da8bf38561384e1300e1384e178ce1787e1f8f61700616d8e178861793172 = true := by decide +kernel
theorem c523 : R 523 8 0x306c7f06c3b06c2b1fc1b09c7f06c1306c2b06d0f0ac1b04c1b43c1306c7f0ed0f0ec2747c1306c270ac130ac7f09c274bc5b18c5b0fc3f1ec5b18cd71bc5b123fd8361d8768f8761d8563982e0b8360d87661826218261f826318261f8263199e378262446309c1b09c1709c2709c25fec2709c5705c2309c1705c2f10c2f0fc3f1ec2f26c2f19c2fa3c2f1026d84e1184c0f8560d84e4384e1384e118361384e158561384bcb84e1385e3185e1f87e3d85e3185b7785e2185e4c5a309c4708c2709c2b06c25e4c630fc7a06c61bac432615584e1384e138560d84e4384e1384e1588e1384e158560d84e1b8ae138261384e178c61787e1d8f6178c61702e178861793186c2708c2709c2709c2708c2709c2b09c25e3c270bc630bc3f0fc7b0bc630bc9b0bc430bc989161384e1384e1384e1384e1384bc784e178c61787e1f8f6178c61791e178861788104 = true := by decide +kernel
theorem c531 : R 531 8 0xc1304c1306c6310c3f1bc3f18c4b100f19860d9ae0d986979841f986618366183413986318c67d87e7d8de7d87e7d8c25d8967d8812283f04c131cc1304c1304c1306c4306c9706c6f06c3f18c6706cbb06c407361384e1382e098361383613076138260d84e3f06c1384e1d84e1385e3385e1f87e3d85e3185e3785e2585e2057b09c1306c260ec2704c13098330482b09c1305c2f10c2f1bc3f1ec2f18c2f19c2f12c2f1024582c1b84e0b0661d0461d82e0982e158861f87c178ce37896203220ac3b05c430fc630fc631bc4b100dd04e130462187e3787e318ce258806e = true := by decide +kernel
theorem c539 : R 539 8 0x10a61d82e0988e2187e3187e31886218908284f09c1212c430fc3f0fc6319c43120f184c218466b84613836098461d8c61f8f4238c637896202d306c131cc1304c1b05c1305c1306c1b09c1b06c2709c1b09c1b06c1b06c1b06c1b09c6309c4309c6f0fc7b09c6309c4b09c40c860da5e0d0860d84e0d84e0d9ae0da5e13836138338784e979861383613a5e6184e130761384e978c631a763787e3da763098625a76206bb09c2704c2309c1b0970f0983f09c2708c2717c2b09c7f09c270bc630bc970fc7b0bc630bc6f0bcbb0bc40aa60983661986098266b9838582e099860b8e6098360d98415986218867d8de7d8c67d87e7d8c25f8967d88154e160b82e118762192e3187e318de5d88081 = true := by decide +kernel
theorem c547 : R 547 8 0x22d8b30c8af04c430fc3f0f8ab19c4312105864531444f8660d826098861f87e1f136338862428225c1b0484b10c3f0fc6327c6710c483c60d1244711443834410fc3d0ec398260d0de0d82c10e2e218861f87e1f87c3593e318ce218827b8914086704c1b10c3f18c3f0fc6310c483761384e138260d82e13836130c609836138fe130bc2784e1d8561384e138e61384e1590e178ce1787e1f8f6178c6178861788617891a4c2704c1b0986309c1304c2616c1214c2704c1709c270bc430bc3f0fc7b0bc630bc670bc430bc489b60b0be1382c2d874258760b8260b8538988e2187e1f0ae3388621890dc = true := by decide +kernel
theorem c555 : R 555 8 0xc1306c1b06c1a23c6710c3f0fc3f18c431211984e158461587445a3e3187e1f87e318c621890968d706c1a348cf04c1b068ca318c22f8ba2dc2b1fc1b04c1a2989621c1b0484e0971b18c670fc3f0fc3f0fc3f18c6310c413fc48cd46516619106098861f87e1f8c6338862420b09c3306c2631c270cc2628c1a1fc3219c2709c171cc3304c1709c270bc430bc3f0fc3f0bc630bc670bc430bc48b446184e1d8444f8262187e1f87e318ce218908c8bf09c270c87704c430fc3f0fc6319c43121191761385611854398262192e1f87e318ce209f096 = true := by decide +kernel
theorem c563 : R 563 8 0xc1306c3b0ec1304c3a3dc3b05c1305c1306c1b0e72f04c4304c3f04c6304c3f04c6310c6f04c489b60982609826158363f82e0982e09856091e60b8260b8263982e098e61d8760b8260b8260b8560b8560b82e3982e2182e1f87e1f8b63182e3782e2475a3bc3b0572b11c430fc630fc6310c431210584e1384e098360b84e0d84c758260d84e3f84c738360984e1584e12e4e1384e1590e178ce1787e1f8f6178c6178de17886178919ac270cc1b098eb09c130cc2638c3236c2705c730cc2705c1709c270bc430bc6f0fc7b0bc630bc670bc430bc48af60b1ce1382c718760d82e1982e118539188e2187e1f1be338de21890dc8db0ec15c7c4710c3f18c3f18c6f10c4841613856118262187e1f87e218ce2189078 = true := by decide +kernel
theorem c571 : R 571 8 0x304c1304c3304c130492e4a92706c1306c1306c5a48c4304c2304c130c91f3bc1304c1a4691706c1244c1b1390f13c1308c1304c731c8de26c9f06c130cc1b16c7f06c1306c1306c5e42c130a82de874641c1640c1706c1706c316861d8360d8761d8260d8361d1fe1d876158fe0d84e1d826098361d873a1826318261f826318261f8263188637826245ca3fc270cc2704c1347c430fc630fc6318c431212d836118747d8761d876158361ce7e098860987e098c60987e09886218de09890fac3b0ec3a19c3b0ec3a3cc2b04c3b0e73b04c4304c3f04c6304c3f04c6310c6f04c488761d8262187e1f8c61f8c62189064c1a3ed461979e3dc271c8ef04c1706c1a368520a73310c430fc3f18c630fc3f18c6310c4141c489b60d87609873cf876158e61d82e0d8361cf36098860992e098c60987e098c6218de08a0118 = true := by decide +kernel
theorem c579 : R 579 8 0xc1b0ac230ec230ec3a64c1b0ec7e56c3b06c121ec1b0ac3b0ac7305c3305c29d7c1310c1325c130fc1251c1319c431bc1312321864c7836098660d86619826098861f87e1f23633886242d306c270c98b0c9866097f068a21fc130c95b0c7ab06c123887706c565bc271c96705c730cc1709831d5c4310c3f0fc3f0f94245c6319c431050f123ad836158461d8461d874bd8361d8fe158461d843d5836090e61d83615876158e60b8261d82e1185608f4e098860992e0987e09226098ce218de08a11d6c3b0ec3a5dc2b04c3b1cc3b0e97305c130ec725bc3b06c1a1bc3b05c1305c29d4c1310c130fc130fc1318c124fc431bc131232182cb58761382cb38760d82e09873a788e2187e1f276338de21890d2c325895e56c322bc1304c430fc3e5593719c431214182609826092a609824a78260d8861d82609296098260928ca1826098361f8760982435826098362d826098249f2749b836098260d87e1ce962126609821ea = true := by decide +kernel
theorem c587 : R 587 8 0xc266dc1b09c130685b09c2710c3f0fc626bc6710c48556198260982609366098364185619826198260935e098260d906158260986619826098e64f866098342b8260983629826098260d8b63aef61785e09821e0c3b0ec3a5dc3b0e99b0ac230ec2262c3b06c1224c3b0ac3b0ac7305c3305c29ddc1328c130fc130fc1254c1319c431bc1312321876098361d876098761d8261d8a61d8361d87609876098760987629874c3874478260cee6098ce098860987e0987e0925e218de09891aec3b0ec3b08c3b08c3b06c3b1fc2b08c3b08c3b0e9830ec3b0ec3a22c1b0ec2b08c3b0ac7f09c5704c2b04c3b04c39dbc1318c130fc130fc124ac1318c431bc1312411874d58761d34e1d87687874bb3461d826418761d8762933ccb8761d3260931cbf8261d2f47314c438261d8a4b52c6098763f06bd6ed6318ce1f87e1f87ca724e218da8989226c1b0ec2b08c3b08c3b0e99e28c3b0ac3b0ec2627c1306c2b0ec3a3cc170cc130a76704c4304c3f04c3f0491f04c6710c6f04c48cd60d83615874cd8560d8a63f32e098360983615836138343f8260d8fe15874b984caf8260d8260d8260d84e12ec62d8862d87ca59de2d8ce218de2d891e0 = true := by decide +kernel
theorem c595 : R 595 8 0x306c7f06c3b0ec2b1fc1b09c1b04c3706c2b1fc1b09c1a31c1306c7f0e99f1499706c2630c1306c270ac270978b16c6716c3f0fc3f16c6310c6f16c48f060d8360d8360d8261d836158360983613836138361b84e13834c78360d8360d84e3384e1f84e1f87e3d84e3184e2184e2461b06c2715c2704c3309c270c8fb09c5709c271cc170cc1709c2709c2f10c2f0fc3f1ec2f10c2f19c2f10c2f122bd8360d836138e60982e0d836138360d84e0d84e0d84e0d8360d30e0d8360d836138ce138861387e1f8f6138c6138861389186c2709c1b09c2709c1b09c1b0998306c263fc2709c2743c5709c2705c2709c270bc630bc3f0fc7b0bc630bc630bc430bc48c360d3860d37e0d84cdd836138361386e0da8e0d18e1383613833db36cbf836131d45f84e0d84c3184e1307612f06318ce1f87e1f8f6318c6218828d891e0c1b1fc1b0ec1b0ac7f06c2706c130dc1b0ac1b1fc2b06c27067b70e97b06c262ec131fc1b09c2b09c25ecc5b19c5b25c3f1ec5b18c431bc59453998761d8761d8760d8763f87609876298761d8560d8763f36e1d8760912e090be1d84e1382614efe098ce0987e0987e098c609366218de09891c2 = true := by decide +kernel
theorem c603 : R 603 8 0xc1705c1305c1304c5b07c1707c1707c5f07c5f05c230dc1705c1f05c1f05c1707c1707c3f04c1307c1b07c1704c1314c1708c1f0dc1f04c2b05c3716c1707c1f07c4f07c1707c170548982e2f8760d8263f8662f82e0d82e0d8360d836098fe198260983e0b836098fe198be1182e0b836198260d876098360d8360d8319ac1304c1304c1304c530ac1306c1304c4f04c2304c1314c2b04c2b06c7f04c1314c1313c1308c531ac1308c130ac2b06c1b15c1306c1304c1304c5f04c2309c2704c4f0ac8706c1704c212760982615826158363f82e0982e09846158263982e0982e098e60b826398761d82e0982e0982e1582e1582e0b8e60b8860b87e1f8f62d8ce0b8de0b891e0c3b06c2b1fc1b09c1b04c3706c2b0e9db0ac1b04c1a75c1306c7f0e9ab06c2635c1306c270ac270979716c6716c3f0fc7b16c6310c6f16c48e161d8361d87609876158361d8fcdf8761d874d31a6098761da1e0d8260d8260cf26098ce0987e098f6093a6098c6218de0989190c1b1fc1b0ec1b09c1b04c1b08c2b06c7f0ac1b04c1a6ec1306c7f0ed0f0ec2633c1306c130ac130ac7f09c25e3c5b18c5b0fc3f1ec5b18c431bc5b123c184e138361382e1384e098361339e1334613824e584e098561384e0984e1338e178ce1787e1f8f6178c617886178861789186 = true := by decide +kernel
theorem c611 : R 611 8 0xc1705c3705c1304c5b07c1707c1705c2307c1705c230dc1705c1f05c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1705c2307c1705c2307c2f07c1704c2b0dc5f0dc2b07c1707c1707c1707c1707c170557982e0b86e0b8ee158560f82e0b8460f82e0f82e0b8461b82e0b83e0b83e0b82e1182e3583e0b82e0f8be0f8be0b8463b8760f82e0b8460f8360f82e0b8460f82e3b8560f85e098be1b8b60f82e0f82e0f82e0f82a9ec2b08c3b04c2b08c1308c1304c1304c2b0ac1704c170ac1310c1325c131ec1279c1319c1b1bc132e2818260982609826098a6158260d8260989e098460982629856098560d8fe09824f3826278b62782611826098a6158363f83609826298b61d82609826098be098561384e0989e1582e0982e0d82a62c1705c1305c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1705c1f13c1f13c1708c1304c1f06c1f04c1a78c1708c1f0dc1f04c2b0dc5f0dc2b07c1f05c1f05c1f05c1f13c4d3160b82e0d82e3b8561583e0b83e0b83e2782e1186e0b82e0f82e0f82e0b83e0b82e0f89e0f89e0b8663b8760f82e0d83e0d8263f82e1983e0b86e0f85e0b83e2f86e1583e0b83e0f82e0b83e2783e0a9db05c1704c1304c1316c1f05c1f05c1f13c1f13c1708c1305c1f05c1707c1705c1f05c1e77c1708c1304c1f06c1b04c1314c1708c1f0dc1f04c5f17c3716c1707c1f07c4f07c1707c170549d82e0b8360b8ee158560f82e0f82e0f89e0f89e0b8660d82e0b8ee0b83e0b82e0f89e0f89e0b8663b8760f82e0d83e0d8263f82e1983e1b83e1782e0b826158b60f82e0f83e2783e0b83e0b82a62 = true := by decide +kernel
theorem c619 : R 619 8 0x306c1b06c1b06c1b21c1b06c1b15c8706c1b15c8706c1b11c4709c1b06c2718c270fc270fc3b1ec2718c2710c27262e5826098460b846098460d86611866098760b8760941e0d8360b8360d8860d87e0d87e0d8ce138de0cb060d4115ec1304c3b04c1304a0f04c1304c2b04c1704c3b05c1305c1304c1310c130fc130fc130fc1318c1b1bc115f2a98260b8660b826098460b8360b8460b8260941619866098660d866118261182e0d82e118260983e0d8260d40e198260f8360983e0b8561987609836298260d8360d8360982226c2308c2308c2308c2304c2304c2308c2308c1b0cc3308c2308c1b0cc3304c130ea0306c1b14c4314c4b14c3f14c671fc6e7f9eccd61d8260982501826098260987609826218261f826258261f8263183637824fa3eb04c1308c1308c1306c4308c13049ff04c1b0cc2304c2304c1b14c2306c13069fb04c1306c530cc3b049f704c1b14c1306c1b06c18d26118461184611846118461182611824f98461184611844f78461184611846198661982629846118460d86619826113d635846118460d866098462986609826298260d8321c = true := by decide +kernel
theorem c627 : R 627 8 0xc1304c1295c1305c1305c1306e170ac3304c3307c1704c1694c2304c2304c1b14c2b04c128fc230cc2304c1b04c1b17c3b07c3707c3b04a4f04c1b17c3b0dc29efccf0bc130446182609826098260d8861182e09825258460984609836298460f8260f826098362d82609846098260d8260983629873dd99e238260869304c1691c1b09c430cc1706c1a90c1b06c3306c3306c271fc3304c1307c3306c3306c2705a3f06c1f0cc1b06c270ec4708c1306c1b06c1b06c3306c18f06158360d83e1383e098360b856158361584e098351d83e1383e0b83e098351b8360d85e138ae098562986e1382e098360984e1384e0f84e0d4660d8360b8260984208c2b0ac1b06c870ac2b0ac2b04c5b06c130ac1b0ac2b0ac2b0ac2b0cc2a8bc1316c2b0ac2b0ac2b06c2b06c2b0ac1b04c1b1dc770ac770bc131dc2b0ac2b0ac2b05c510960b82e0d82e1382e0f82e0f82e0f4560b8460f82e0b86e0d44e0f8ae2b83e0b8a60b4460f82e0f96e0b8460f82e1788e0f8362982e1382e1584e0d85e178ae3b856178561385e0f82e0b83e1a98b08c2308c2313c2305c5305c5339c5f08a1f13c231ac1714a1b17c530ac2305c5305c5315c5705c2b05c58aa60b82e0982e098262d8560b83e0f82e0f82e1b826298560b8560b82e0f83e0b83e0b8460b42e09826158360d82e158261182e0f86e1b82e1b83e0983e0f83e1582e0b4221c = true := by decide +kernel
theorem c635 : R 635 8 0x306c1a9fc1b07c2707c1f09c1f05c1e99c2707cbe97c1f05c2707c1b06c2f09c27069f30ac2707c5b09c1f09c1b09c1b09c3707a2b06c3709c1b20c2f0bc1f0bc1f0bc1f09c2f09c1f07c27074c58260b826098260b8360b846098260f8360f84609846098360b82609826098360d83611826118260d8a61182611866118660b85609836118260d82e0d826087d304c1304c1304c12a0c1b04c1b04c1b05a7f10c1308c1304c2706a4306c1308a0a7bc1a9ea769cc130cc1309c1b06c1308c3306c170ac1b04c1b04c1b16a2687c1310c27097c709c1709c8706c53144ed82e0b8360b85e134de0f82e0f82e0f82e0f8860b8660d8352184e0b83e0b8660af860f82e0fafe0b865294960f82e0d83e0d8660b84e0b8560f86e0f85e178562b8d61b8b60f82e0f82e0f82e0f82e0b94e0f82e0aaa308c2308c2308c2308c230ac2308c1708c1705c230ac2308c1708c170cc3305c2305c2b0ac2308c1705c2308c1705c330cc1708c1713c2308c2308c170cc1308c3305c1304c530ac170549d82e0b8260b826098b60f82e0f82e0b8460f82e0f8860b8461b8250583e0b83e0b82e0f82e0f87e098260f8360f82e098460b8360b8560f86e0f82e098561b8b60b4361b8560f82e0f82e0f82e0f82e0f82e0aa5308c2308c230ac229ac1708c1699c230ac227bc1708c170c7c305c3e98c2308c170ca3b2ea2f05c5b16a230ac17052e58360f8361b86e1383e1383e1383e5f4be0f89e1383e0d8361784e13836298561383e2d84e0c0fe13836138361386e0f96e0d86e138361785e0f85e0f85e1584e1783e0f4b61383e0f84e0f82e0a0f276 = true := by decide +kernel
theorem c643 : R 643 8 0x305c1704c1704c1316c1f05c1f05c1f05c1f10c3704aa707c1707c1705c1f05c2305a9f07c4f07c4f05c2304c1307c1b07c1308c170655715c1f0dc1f04c3717c171ac370ac1f07c1707c1707c1707c17055158360d8260d54e0d84e21826138260d3fe0d84d51836098360d84e15836098354d836135260984e1384e1384e0d836285f305c1704c1704c1316c1f05c1f05c1708c16a7c1f05c1f10c1708c37049ff07c1707c1705c1f05c1f0fc1304c1f06c1954c5552c1f0dc1f05c130ac16a5c3716c16a3c370ac1f05c1f05c1f05c1f054ed82e0b8260b826098b60f82e0f82e0f82e0f8860b8461b8203f83e0b83e0b82e0f82e118283d83e0b83e278260983e0d83e098460b8360b8560f86e0f8261b8be0b8d61b8560f83e0b83e0b83e0b83e0b82a8ac1705c1305c1304c5b07c1707c1707c1707c4305c730dc12a6c1f05c1f05c1707c171cc16a5c1f05c1f0fc171cc1304c1f06c1f049f705c1953c5707c3707c130dc5b05c6b07c1f05c1f05c1f05c1f05c154560b82e0d82e1382e0f82e0f82e0b8460b8d60f82e0b86e0d5260f8ae2b83e0b8a60b51e0f82e0b8460b8d60f82e1788e0d8a60b84e0d85e178ae178ae178561385e0f86e1b82e2d88244c1704c130dc1b0dc2304c3704c12a2c1b08c1308c3706c370ac1308c330dc2b04c1307c1b07c2304c230dc1b05c2305c2304c1b08c1306c3706c13043c18262d826098b60985e0986e2d8261b8b61b50e0984609825418260986e134de1b826118b53586e2f86e2f826118252b8261748e1b826118660d8b6438360986e098b61b8be0b9ce098561785be585e6b85e2b86e2d8b2b2 = true := by decide +kernel
theorem c651 : R 651 8 0xc1304c1304c2b06c7f05c1305c130ac123cc1704c1704c7305c131cc3b0ec1704c1704c170ac170ac1705c7305c4305c970fc3f16c6305c6f05c48eb6098261d8261582609576098261d8561d82e0982e09826098860987e0987e09886098c60d8de0989140c1b1fc1b0ec7f06c271fc1b04c7f06c2b0eab70ac1b04c1aacc1306c7f0e9770ec26abc130ec270ac130ac7f09c25f4c5b18c5b0fc3f0fc5b18c431bc5b123e98260982609876158260b8260b826098260d82609826098261d826098860987e0987e0987e098c60d8de098915ec1304c1304c3b0eab704c1304c130ec1306c12aac1304a0f0e9730ec1b04c1304c1b04c130ec1b067cf10c430fc3f0fc3f18c6310c6d62c48e160982609826138355982e0982e09826095560d8260b826392dc7b82e398260b8260b8e60982e1382e3982e3982e2182e1f87e1f8c63182e2182e2475b04c1304c130ac1b1fc1704c1704c2b04a0f05c1305c131cc3b0ec1704c171cc1305c2b05c730ac1705c7305c4305c970fc3f16c6305c6f05584e660982557826098255582609826158260b824378260b826098260d8860d87e0d87e0d87e318c60d8860d89154 = true := by decide +kernel
theorem c659 : R 659 8 0xc1b1fc1b0ec7306c2b1fc1b1fc2706c131cc1b0ac3ab5c2b06c1306ad304c1b1fc3ab3c3b09ac704c3b09c2b04c2b1fc27097df16c6316c3f0fc3f16c6310c6f16c49096158461d8461d8761d5ae1d8461d825618761d8763f8461d8561d82e1182615826098261cfb6098860987e0987e098c6098c6218de09891b8c2706c2721c2706c26b4ac304c3306c1309acb11c263dc2709c171cc1305c2705c1305c2709c270bc430bc3f0fc3f0bc630bc630bc430bc48e160d85611876118761d59e0d8763f85611876115961d8360915e0d8561d8563982e1982e14fae098860987e0987e084de098ce218de09891b8c46b1ac30ac230ac122bc1310c3f0fc3f18c6310c485560982609826158363f82e0982e098560957e0b8260b8263982e098e61d8760b8260b8260b8560b8560b82e3982e5182e1f87e1f8b63182e3782e2475b04c1304c12afc1b04c1280c1304c1306c1b06c1b10c1b0fc1b0fc1b18c271bc1b12c1aa624582609826098560d8fe0b8260b82639856094060b8260b826398761d82e0982e0982e0b8e60b8860b8961f87e2d8c60b8de0b5299a = true := by decide +kernel
theorem c667 : R 667 8 0xc1304c1304c2304c230cc130cc12bbc2304c2317c2304c22b7c230cc230ec131cc5f0ec12b37e735c5706c6706c3f06c3f06aeb10c6f06c4b06a54eb57782e2b88e0b88e2b88e1384e275966b8861f87e335ce218952834b04c271cc270ec2309c2309c2708c1304c4f09c1704c4304c3f04c3f04c4b04c670bc6f04a4c9660d8360d5d60d8be0d8be1b84e1b82e0d8363f5ce098362986e2f8362f83e1383e0b82e0b5b609836298361386e098362d83612fc6d38ee0f83e0f8360b8360f8360b8361b86230c4711c47058f730c430fc630fc6310c4a9211988d7188e23826235bd638363187e1f87e3188625488aaae305c3306c330cc1b0cc4706c3306c16b0c1aaac1b06c1706c7306c2710c270fc270fc6319c2710c2712c26902d15be2388e2315e2187e1f8cd6d8862547882 = true := by decide +kernel
theorem c675 : R 675 8 0xc1304c1304c2304c2304ae308c1308c130cc3308c3304c130ec12b57ef09c4706c6306c3f06c3f06c6310c6f06c4b06a80c3609836118261182611826098760957e0d8360d836518361f8361f8363384e37836258355248b08c2308c2308c2308c1b08c1308c2308c1b0cc3304c2308c2308c1b0cc1308c3308c130ec1b06c5328c530fc530fc5319c7f1b5931235d84e1384e138361390d7183612fd6138361390d7784e2384e138561384d6984e1384e13a5e2b85e3185e1f87e1f85e3185e2185e2585d366e308c2308c2308c2309c2304c2308c2b08c230ac2309c19fac2308c2309c470cc2704c2b1fc2709c5b18c5b12c530fc5b18c431bc5a9a35d8461184611856118460b846158461182e1182e19866118460b8660b8260b8563982e0b82e5182e258a61f8b63382e3782d4e64304c1708c1308c1b08c1308c3308c3305c3b048f306c1706c1b10c1b0fc1b0fc1b19c271bc1b12c181f2958461184611856118460b8460b84611856118460b8460b866198461182e1982e0982e158e60b82e0b8860b8962987e2d8ce0b8de0a0f1ae = true := by decide +kernel
theorem c683 : R 683 8 0x304c1708c1b08c1308c1308c1308c2304c2305c3b06c1706c1b10c1b0fc1b0fc1b19c271bc1b12c1ac129582e0b8260b826098b60f82e0f82e0f82e0b8461b8258383e0b83e0b82e0f82e1182e3583e2783e2782e118260983e0d83e098460d82e0b8460f86e0f8261b8be1b8560f83e0b83e0b83e0b83e2789a76c4706c2311c2306c46c0c4711c4711c1306c4711adebfcc30ec670ec3f0ec3f0ec3f0eaf70ec4168c48a560d84d818ae1984e1984e2384e2388e0b8660b84e1385e2185e1f8761f85e3385d7985e2185e244dabfc270cc2b0cc2a2bc1310c3f0fc3ebec671059c506098be1d8761d5ee1d826218662f84e1d5e61d8761d836098fe198260986e13876098861d8761d8756d87609876099f60d8360d889a4c3311c4711c330cc4711c4705c330cc1b0cc4709c4619cc30ec430ec3f0ec630ec3f0ec630ec4166c48a560982e11826118260d846098460b84609846198461982e1d8255d8360b8360d8860d92e0d87e0d8ce138de0d8960d5117c = true := by decide +kernel
theorem c691 : R 691 8 0x311c1b08c4708c1b11b2f11c4711c4704c1b11c1b0cb2b30c3b19c3b0fc3b0fc3b0fc3ac8c3b105b3122958361365e2b866138661388e138662b8260b8660b84e1385e2185e1f8761f85e3385d8f85e2185e24502cac270cc2b0cc2a2bc1310c3f0fc3ec9c67105ac506138be1d8759187609886198be138758f8761d8760d8263f866098461d8461b84e1d82629876158361d8661d836099f60d8360d889a4b1b11c4704c46c5cc318c3f0fc3f18c4312b0c4b58d82e198660d8660b8660d8660b6260d8360b83639836138861387e1387e318ce13886138961361140b16c4c2b08c2a2bc1310c3f0fc3f18c6310c484b60982d878361982e0d835858360d8660d8660d84e3f866098260f8660d8660d84e0b82e0b8660d8661d8260d8360d8360d8660d831a4 = true := by decide +kernel
theorem c699 : R 699 8 0xc2711c1304c4633c630fc3f0fc6310c4b1011988c6784e15846158268d8861f87e1f8c6318862428304c1233c3304c1304c7304c1304c2b04c1704b3304c1704c1306c4306c3f06c3f06c3f18c6706c4306c48aa6238362388e2388e2384d9788d8d836238361919661876318761f8761f8761f8763187620bbe244db06c8706c4711c5706c2706c5721c1b09c1b21c26c0c4715c8711ae306c5715c27098c709d2f09c2b18c2b0fc3f0fc2b18c2b105d71235d88e0d846238460d88e4388e2388e2388e15846118260d88e0d864619861d8c61d87e1d87e1d87e1d8c61d882e789172c4706c1b11c1b06c4721c4711c4711c5721c4709c1b11c1b0c8bf30c3b18c3b0fc3b0fc3b0fc3b18c3b105c7122d188e0d846238460d88e4388e2388e23856118462382611836238361988c5d07e1d8c61d92e1d87e1d87e1d8c61d882e197186 = true := by decide +kernel
theorem c707 : R 707 8 0x306c8706c4706c5706c2706c4706c8715c1b09c1b21c4743c4709c4715c570ac263ac274bc270ac630ac6f0fc7b0ac630ac417ec48d26198362388e198662388e2382e198360d88c6d9861d8861d8de1d8c61d87e1d8c61d882fb8912cc1705c3705c1304c5b07c1707c1705c1f13c1708c3705c1707c1707c1705c1f05c1707c4f07c4f05c2304c1307c1b07c1705c1f05c1708c1f04c1f04c2b07c5f0dc2b07c1707c1f13c1f05c1f05c153b613856118262187e1f87f298ce21b8878c1b08c4708c4711b3f11c4711c470ac2308c1306c4706c3235cc30ec630ec3f0ec3f0ec3f0ec630ec4179c48af60d88e0d8460d836438360d8361188e0d856118462b836098360d8360d836138c61387e136761d8f6138c613886138917cc4708c4711c4711c4708c1311c3234cd70ec630ec3f0ec7b0ec9f0ec630ec4392c488761388e098260988e0919e3187e1f87e318864d668a0 = true := by decide +kernel
theorem c715 : R 715 8 0xc4706c1b11c1b06c4711c4711c5721c4709c1b06c1b118ff30c3b18c3b0fc3b18c3b0fc3b18c3b10617122a988e0b82e0b88da78861f8c61f8c621896202330cc1b11c470cc3311c4711c170cc1b06c463bcc30ec430ec3f0ec630ec3f0ec630ec4181c489662388e2382e198247b9862187e3187e318866d690a0c1304c1304c1304c1b10c2305c1304b4b08c1308c1306c5308c1f04c1f08c1308c1306c1704c1308c1308c3b04c2b04c1b14c39fcccf11c13043998260982e11826118361182611826118261186611826118260982e1d824798360b8360d8860d87e0d87e0d8c6138de0d9b60d6899ac2308c2308c2b08c2305c2305c2308c2b08c2305c2305c330cc2308c170cc1708c2305c2b05c2b1cc1705c1710c1736c530fc5b18c171bc16d039982e0b8260b826098b60f82e0f82e0b83e0b83e2182e1186e0968e0f82e0f82e0b83e0b8460b6860f89e0f89e0b846098260f8360f826118360b82e1183e1b83e098560b86e2f82e1b8560f83e0b83e0b83e0b83e0b82ab2 = true := by decide +kernel
theorem c723 : R 723 8 0x304c1304c1304c131cc5adbc3704c3704c3716c1308c1304c5b04c130dc26dac3704c5b0dc4f0dc4f04c2304c131cd72bec1b12c130dc5b04c230dc130dc3304c3713c130ac2f0bc9b0bc170bc170dc330c5158a6738a6298a6158a60b8a60b9ce836ce2f8a5b189e3f6b60b8a5ab82e838a66b5ed758a63988653a74018b62f82e2794986c1304c1304c1304c5316b6306c130dc130dc5f0dc5f04c2304c130bc26bcc3704c5b0dc5b0db5f04c1314c5b0ec3b06c7f04c1314c730dc130dc130dc5b05c2f0bc1313c1305c3705c370c4b185615876158ee158fe156b63b856178560985641886158661d84d798ee1585e12ffe0989e4189e158663b8763f8561d9ae1d5ce13826218663b8ee0985e098562d85e9d85e0989e3b82e1782e3b8aa76c1304c1304c1304c5316b5706c130dc130dc5f0dc5f04c2304c1316c1304c2f097ff0dc170dc3f04c2304c1314c5b0ec3b06c5304c1314c730dc130dc130dc5b05c2f0bc1305c1305c3705c370c4d98361d8261d6a61d87615833fd826218261f826318261f8266388637826d43c304c1b0ec3b08c1304c3ad3c3b0ec2b1cc3b05c1304c1704c1b06c39fdc1310c130fc1318c130fc1318c431bc13122e58362388e2388e0d88da99861d8861d87e1d8c61d87e1d8861d886d5890e6 = true := by decide +kernel
theorem c731 : R 731 8 0xc2706c2721c2706c266ec5709c130cc1704c2746c4709b4f09c1704c1709c1704c1709c2709c2f10c2f0fc3f1ec2f18c2f18c2f10c2f12371826098260984e0d3760b8260b82619826098e60b8260b826396f5bb82e398260b8260b8260b84e0b8e60b8e60b8860b87e1f8f6318ce0b8860b891d6c1304c2b04c2b06c7f05c1305c1308c2b04c7305c1305c131cc3b0ec1704c171cc1305c2b05c2b05c171cc1710c1725c3f1ec5b19c171bc172e399846118461184613846098461383581826118462388e098661186613826158fe1384e2d8ce2d87e2987e2d6c6218de2d89186c1b21c1b11c1b15c1b09c1b11c1ac0c5706c8709c1a02c4743c46bbc1b15c570ac26dcc274bc270ac670ac3f0fc7b0ab5b0ac4189c48d7611846118461184e118261184611846158461184e0d0162388e098461186613826158fe1384e2d8ce2d92e298f62d6ae218de2d971a4c1b1fc1b0ec1b0ac7f06c2706c130dc1b0ac1b1fc2b06c7f04c1adcc1306c7f0eacf06d46bfc131cc1b09c2709c2601c5b19c5b0fc3f1ec5adbc431bc59883e984e19836136e6138261984e1984d658660da8e138ae1384e0b8e60982e1384e178861787e1f8f6176d6178ce1788616c3986 = true := by decide +kernel
theorem c739 : R 739 8 0xc1705c3704c1304c5b07c1707c1707c1705c2304c1707c1705c1f05c2305c6b07c170702b04c1307c1b06c1708c1f05c1308c1f0dc1f04c3716c370ac1f07c1707c1707c1707c4f1348982e0b82e1b82e098262d83e0b83e0b83e0b82e1186e0b82e0f8260b83e0b82e0f82e0b82e0f89e0f82e118260983e0d83e0b82e0f82e0b8460f86e0f82e0986e2786e1583e0f82e0f82e0f82e0f82e0aa0305c170dc1704c1316c1f05c1f05c1707c4f05c230dc1705c1f05c1f05c1707c1705c1707c4f07c4f05c2304c1307c1b07c1705c1f05c1708c1f0dc1f04c2b07c5f0dc2b07c1707c1f13c1f05c1f05c15406138660d84e1384e098661384e196a6138ae1384e0b8e60982e1384e178861787e1f8f617ca6178ce1788617b8968c4706c5706c8709c1b11c46e1c5706c5706c8709c1b21c5721c4715c8711c2706c5715c2b099c309d2f09c2b18c2b0fc3f1ec2b18c2b106571239988e0d88e2388e0d88e4388e2388e2388e1388e2b90e0d8ae0d84e0d37c21876318761f8763d875c18763187620ca6245f309c1b09c2709c2706c2721c2709c2709c4709c270dc2b09c266ec2709c2709c2f18c2f0fc3f1ec2f18c2f10c2f26c2edf30d84e2784e1384e0d84e4384e1384e2384e1584e133761384e138ae178c61787e1f8f6178c61788617896178815e = true := by decide +kernel
theorem c747 : R 747 8 0x304c130ac130ac1b1fc1704c1704c230ac131cc1704c1704c7305c131cc3b0ec1704c1704c170ac170ac1705c7305c4305c970fc7b16c6705c6f05c48f06098261587611826098263982609826158760b8260b8261d82e0b826098860987e0987e0987e098ce0d8de0989168c3b0ed0f0ac130ec7308c3b05c130ec72dec3b06c1accc1704c170a81304c4304c3f04c7b04c6704b9310c6f04c48b96098361d8761182609875bb8760b8261d82e398260d8361d01e098860987e098c60987e098c6218de0989154c1304c1304c2314c1304c530ac1306c1304c4f16c1308c1304c530ac130ac1b1fc1304c5304c4f16c4f04c2304c2304c2b06c1b04c2304c4f17c2b04c1304c1317c1308c2709c1313c2b21c1305c1b0550182e0b86e0b826098b60f82e0f82e0f82e0b8461b82e0b83e0b83e0b82e0f82e1182e3583e2783e2782e118260983e0d83e0b8460f82e0b8460f86e0f8261b8be1b8560f83e0b83e0b83e0b83e2789a76c1308c1305c2304c2306c2304c2304c2304c2308c1308c1305c3b04b8f06c1706c1b10c1b0fc1b0fc1b19c271bc1b12c1ae232182609856098560d8fe0b8260b826118560982e098e60b826398761d82e098260982e0982e1582e0b8e60b8860b87e1f87e2d8ce0b8de0b891c2 = true := by decide +kernel
theorem c755 : R 755 8 0xc1b06c2306c2306c1b21c1b06c1b08c4706c2b08c2304c1b06c1b06c1b09c6309c3f09ba30ec7b09c6309c4309c48b96098a60982609846298760983609826298e60982629826098361d70609826298262f8e62f8261182629826298761d93e0d90e098262f8a60d82609824e98262f826158a63508c0d82615826158262d8362ca2b06c8706c4706c5706c2706c4706c8715c1b15c1b21c2706c8715c8711c5721c4709c1b15c570ac2673c274bc270ac630ac3f0fc7b0ac630ac41a1c48f06238361188e118362390e2388e2388e158461188e2b846238260d88e238ace59861d8c61d87e1d87e1d87e1d8c61d8834189190c2709c2309c270ac1b09c8709c2709c2306c2709c2b0ac27099c709c5708c2709c270bc630bc3f0fc7b0bc630bb9f0bc430bc98cd61384e1184e138560d84e4384e1384e1188e1384e158560d84e1b8261384e178c61787e1d8f6178c61773617886179317cc1316c1304c130bc130dc1308c5b0dc5b0dc1304c5b04c130dc26dfc3704c5b0dc5f0dc5f04c2304c5b04c2ecdc3716c1306b9704c230dc130dc130ac5b34c3717c1739c130ac2f0bc9b0bcd704c2b0dc5f1752982e0b86e0b826098b60f82e0f82e0b83e2782e1186e0b82e0f82e0f82e0b83e0b82e0f89e0f89e0b846098260f8360f82e0b83e0b82e1183e1b83e098560f8be1b8560f82e0f83e2783e0b83e0b82a76 = true := by decide +kernel
theorem c763 : R 763 8 0xc1705c3704c5304c1316c2b05c1f05c1707c4f05c230dc1705c2b05c2b05c1707c1705c1f13c1f13c1708c1304c2b06c1b14c1707c4f04c2307c130dc1307c4f04c2b07c1f07c4f0ac1707c17054d982609826098560d8fe0b8260b826118560971e0b8260b8263982e098e61d8760b8260b8260b8560b8e61582e0b8e60b8860b87e1f87e2d8c60b8de0b891eac1705c1305c1304c5b07c1707c1708c1707c1707c1708c3704b8b07c1707c1705c1f05c2305c6b07c4f07c4f05c2304c1307c1b07c1308c1b05c1708c1f0dc1f05c130dc5f05c6b0dc2b07c1f05c1f05c1f05c1f13c4d59611846118461184611866118261184611836198660984611846118361982611866118261d8360d8a6218a61f8a61f8a6338fe36d26246bb04c1304c1308c5304c1314c2b04c1b04c1313c5b04c2304c1314c2b04c2b06c7f04c1314c1313c5b13c1308c1304c530ac1b1fc1b15c1304c4f17c2b04c1304c1317c130ac2709c1313c2b05c1305c1b0551582e0b8260b826098b60f82e0f82e1182e0f82e0f82e1186e0b82e0f82e0f82e0b83e0b82e0f89e0f89e0b846098260f8360f82e09835d382e1183e1b83e098be2f86e2f82e1b8560f83e0b83e0b83e0b83e2789a9ec2308c2308c2308c4708c1308c2308c2311c46cfc1308c2308c2308c4711c1308c3308c130e9db3081f14c6314c3f14c3f14c6310c6da3c48e160d90e0d88e0d8ae0b836138362388d9f8ae0d84e0d90e2b90e238ae4388e138362b8ae1584ceb84e9784e158c61587e1f8f6158c61588345891cc = true := by decide +kernel
theorem c771 : R 771 1 0x60b82e1b82e098262d83e0b83e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e1182e0f89e0f89e0b846098260f8360f82e0f82e0b8460f86e0f8261b8be1b8560f83e0b83e0b83e0b83e2789a6c = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88))))) (appendSafe (appendSafe (appendSafe (cs c96) (appendSafe (cs c104) (cs c112))) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))) (appendSafe (appendSafe (cs c144) (appendSafe (cs c152) (cs c160))) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))) (appendSafe (cs c216) (appendSafe (cs c224) (cs c232)))) (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))))) (appendSafe (appendSafe (appendSafe (cs c288) (appendSafe (cs c296) (cs c304))) (appendSafe (cs c312) (appendSafe (cs c320) (cs c328)))) (appendSafe (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (cs c384))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c392) (appendSafe (cs c400) (cs c407))) (appendSafe (cs c414) (appendSafe (cs c421) (cs c429)))) (appendSafe (appendSafe (cs c436) (appendSafe (cs c443) (cs c451))) (appendSafe (cs c459) (appendSafe (cs c467) (cs c475))))) (appendSafe (appendSafe (appendSafe (cs c483) (appendSafe (cs c491) (cs c499))) (appendSafe (cs c507) (appendSafe (cs c515) (cs c523)))) (appendSafe (appendSafe (cs c531) (appendSafe (cs c539) (cs c547))) (appendSafe (cs c555) (appendSafe (cs c563) (cs c571)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c579) (appendSafe (cs c587) (cs c595))) (appendSafe (cs c603) (appendSafe (cs c611) (cs c619)))) (appendSafe (appendSafe (cs c627) (appendSafe (cs c635) (cs c643))) (appendSafe (cs c651) (appendSafe (cs c659) (cs c667))))) (appendSafe (appendSafe (appendSafe (cs c675) (appendSafe (cs c683) (cs c691))) (appendSafe (cs c699) (appendSafe (cs c707) (cs c715)))) (appendSafe (appendSafe (cs c723) (appendSafe (cs c731) (cs c739))) (appendSafe (appendSafe (cs c747) (cs c755)) (appendSafe (cs c763) (cs c771))))))))
end Cpd3
namespace Cpd2
def R := chunk book pd2 pd3 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd2 i n := chunkSafe Cpd3.safe ok
theorem c0 : R 0 8 0xc3713c4f0ac4f0ac4f13c1f32c4f07c4f14c530ac7f07c1707c4f0ac370dc370dc532bc1f07c1f0ac1f07ccb12c4b12cd331ccb2aca310c4f1239986e278a62f8be1589e0f89e0f89e298a6158fe0f82e0f89e358561b86e1b83e1b83e0f83e1595e0f89e1599625896259a6499965592e1f89e2473304c1304c2304c2304c1314c2b04c1b04c1313c1308c1308c1308c531ac2b04c2b06c7f04c5b04c1313c5b13c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c1313c2b21c1305c1b05c5b12c5b12c7324c5b230070f6058461184611ab6158462b8462f846158461584635866538462f8be1185611866198a6298ae2b8be158562b8be258be2594e4996e479663d8962473308c2317c2313c2305c2305d0714c5f08c6b13c231ac172dc2317c230ac2305c231cc5315c5717c5f05c4f17cc717c9324c932dcbb24c6717c48e66118462f846158463582e118be118be118d6278460b96e118be2f8a6158460b846398a6198b62f8be0b82e2f9562f9564791e2f976558de27891ccc1705c3705c1304c5b07c1707c1705c2307c1705c230dc1705c1f05c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1705c2307c1705c2307c3707c1704c2b0dc5f0dc2b07c1707c1707c1707c1707ca307c9401cb30dc9307ca98161184615846158463582e1182e11856118d60b8460b8665389e118d6158460b8660b8460b8562f8560b82e278862787e1f8f62f8ce278d801891cc = true := by decide +kernel
theorem c8 : R 8 6 0xc1b07c1f06c1f09c1f07c270ac1f13c1f13c2707cbf32c1f13c2707c1b06c2f09c2707c1f05c2707c1f05c2707c2706c2707c1b20c270dc1b0dc2706c830bc1f0bc1f0bc1f0bc1f09c1b09c1f09c1f09c1f09c1f2fc9728ca352cc72fcab070018160d83e0d86e1b84e0f84e0f83e2784e0f83e2784e0f8360d85e1384e0f83e0b84e0f83e0b84e0f82e138361383e0d9061386e0d86e138361783e1783e1783e1783e178360f84e0f84e0f8565b84e0f83e2784e0f97e4b92e59a964997e5583800c0b06c1b06c1b04c1b04c1f05c1b06c1b15c270ac1306c5304c2716c1307c2707c1706c1b0bc2706c5715c1306c3306c5715c1306c3306c1304c130dc1309c2709c2707c2707c1305c1f06c1707c1305c1f06c1709ca309c9709c930bd8d7260d8360d836438ae0d8ae2b836118ae2b836118560d8360d8ae2b8ae2b8560d8462b8d62b8662b94e0d846158560d8ae0d8ae11836198ae19836198560d85e2b85e2b85e2b85e2b8ee17856158ae2b856158ae2b85651856598ae49a872000800c0b05c170dc1707c1707c1705c2307c1705c2307c1f05c3705c1707c5715c1f13c1708c171ac1f05c1f2dc1708c1f05c2f11c1f05c1708c1f05c1708c2705c2f15c2f15c2f15c2f15c1f0dc1f05c1f13c1f05c1f05c1f31c1f24c9324d433fc340060582e0b86e0b85e2b8ae0f82e0b8460f82e0b8460f82e1b82e0b83e0b83e2782e1182e3583e0b83e5b82e1183e0f82e1788e0f82e0b8460f82e0b8461382e0f82e178ae178661b8b60f86e0f82e0f82e0f82e0f82e0f9560f956c7c863b9fe0e00302 = true := by decide +kernel
theorem c14 : R 14 8 0xc3717c1f17c1f17c1798c1705c5f14c5307c1705c1705c5f1ac771dc170dc370dc5f07c1f05c1f13c1705cd319c9324ce319c9324cd30fc5f193998260982611826118260984e0982e0b8260b8be0984609846098462994e098262982e098a60b8260b8be0b8be0984609846098a613846098460b82e098661d8760b826098be09846098260b82e1382e0b8e60b82e0bc060b9263fa6e499263987b02c2308c2308c2308c1737c3313c2308c2356c1708ca705c2313c4f08c2308c1708c5314c330cc1708c1705c4f80c4f24c6b91c9324ca71ec931939986e2f8be0f8be0b8be2f82e6982e0b8be298a60f82e0b82e0b8be0f8ee0f86e1b8a65783e0f82e0f82e0b9a6378de379a63395655996218be367330dc5f14c5f17c1f17c1717c1717c5314c1f05c1705c1717c6b07c7707c3705c3707c1f05c1f13c1741c1734c6f1bc6f34c672acab32c3f17c6ce66098260984609846098262984e0982e0982e2f8261182611826118a6538260982e098a60b82e0982e2f82e2f82611826118262984e118261182e0b826198361d826098262f8261184e1382e0b84e0b82e3982e0b82e3782e378e69bb1e478b61ec0b08c2308c2356c2308c1708c4f08c2308c1708ca705ca70cc4f13c2308c230cc2314c5315c5705c2305c1713c6f13c6f29e4790c8f2dc7b1bc6ce66198662f866158660b8660ba0e298be1994e278665382e6f866278661586643866398a62b8ae158be0b89e278ce278ce9bc8e7f9765b8ce2f8d9cc = true := by decide +kernel
theorem c22 : R 22 8 0xc1705c3705c831602b07c1707c4b05c6b07c4305c6b0dc1409c1f05c1f0502307cb705c6807cbb07c4c06c3f05c6b200170701307c4b05c9b0700f05c4307c3707cb720c4b0dc5f0dc4307d6f07c9b07d23070094f6398e6418b65f83e0b83e2782e0f8b63982eb182e2d82e399e65f97e1b8e67982e3982e2d9c60b97e0b82e4b8f7598ce858de4b8966588665879ccc1317c1317c5b17c1304c1304c5b05c1316c1707c1732c1313c1704c1314c131cc1314c1316c270ac130ac1705c1317c1304c1706c170dc1314c1704c530bc2f0dc1f04c2b05c1305c1f09c1f05c2705c1f05c1f05c9705e030dc6f28c4b16c3d816098be098be09826398260984e0982e0f8262782e098262982639826298262d84e158261582e0b826298be358260982e0d82e1b8262982e0985e1786e0f8261586e098560b83e1383e0b8261582e2d83e2782e0f82e4b82e4986e3792e258b61ec0b14c5f17c5f17c4f17c5f05d0717c1717c5f0ac4f1fc171cc1714d5b1dc770dc8305c5305c2b05c2b05c4f41c7b13e0338c6f28c4b28c4317c78e66298a6738be2f8562f82e2f82e2f8be1589e3f82e3982e2f8ee3b86e4186e2995e0b8560b8be3582e2f89e838f627926718de598961f87e2f8f1ccc1304c1308c1308c1304c530ac1306c1304c4f04c2304c2304c2314c6b0ac130ac1b1fc1304c5304c4f16c4f04c2304c2304c530ac2b06c7f06c5704c330ac1304c1304c5f04c2309c2704c4f0ac8704c1706c1716ca316c3f1cc9316c6c01c498161b8be2f83e2f8be0b8be2f82e2f82e2f8a62983e0b82e0b82e2f8ee3b82e1b82e1b83e0f82e0f82e8382e698cf01c06718ce6398e698862f8c9cc = true := by decide +kernel
theorem c30 : R 30 7 0x61b89e298be2f8562783e2783e278a6298563f83e0b83e280ae1586e1b86e0f86e0f83e0f8566f8982999625896259a649996540361f9c62470b08c2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c2308c2308c331104f04c5308c4705c2308c1305c2308c2308c2b11c4704c230cc2304c530eccc0cc5312c5312c5336c5312c5336c8f2a0171053d8661986611866118661988e220960d8660d86619846198661994e198661983619836198660d8fe1988e15866118360b8661188e238361982e0d8660d8261d8260d830178fe258fe258fe478fe259b6498fe5402620aa305c170dc1304c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f07c1708c1f13c1708c171ac1304c2706c1308c170dc130dc130dc5f04c2b07c1f05c1f05c1f05c1411c1f12c1f12c4b12c3724c1f2ac1c03c1f1258d84611846118461184611856118460b8460b84611846118d611846158461182e1182e198660b82e11856158461182e1182e35846118461182e198261182e0b826098560b82e0b8960b8960a086298962d9260b9560b882b2c2b0ac130ac130ac2b08c770ac2b0dc2b0dc2b04c2b0ac130ac832bc2b08c370ac3704c5b0dc370ac130ac2b08c770ec3704c130ac3705c130ac3704c1313c5f0dc3716c3712c3712c4b12c340fc8324c372ac371055182e0b86e0b85e120760f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0f95e0b8460f82e398281b83e0f82e160661390e0b8460f8301783e0b82e178561b8560f86e1786e2d83e2789e0f8960f896258966d9260fa560f91e0e012da = true := by decide +kernel
theorem c37 : R 37 6 0xc370dc1b0dc1b0dc3705c3731c270dc270dc3717c270dc3717c270dd4823c3716c1b0dc3706c370dc1709c2c22c270dc3717c3717c270dd4b34c3717c2707c3705c1b0dc1b31c8821c270dc3716c270dc3716c2420c3716c2707c1b0dc270dc1f13c1b20c341fc270dc1f41c1b20c3718c8b6bc8b26c8b69c881ec2707c1b07c2707c340fc270dc372dc270dc3718c2707c371793983e0f84e0f916160ee1783e0f82e1783e0f89e1783e0f89e1783e0f82e1383e0f85e0f85e0f83e0b83ecb85e1583e2783e2785e0f97e6583e2785e0f9783983e0b9103785e0f84e5585e0f83e0b85e0f83e0b8583583e0b85e0f84e1b85e0f916479164184e1b85e0f84e1b85e0f83e9185e0f83e5585e0f83edd85e0f83e7f85e0f83e9585e0f83eb785e0f8383385e0f83e9127308c6b08c2308c5708c5b08c2b08c6b0ac230cc8416c5f17c230ac6b08c5412c5b08c330ac5f39c2b3503b1706317c4b12c4b17cdb23ca80ac40e660b82e1b82e0b826098b60f82e0b8460b86e0b82e0f82e0f82e0b83e0f82e0f89e0b846098260f8360f82e0f82e0b8460f86e1b86e1b8be098560f83e0b83e0b83e0b83e2583e258962586e4983e5583e2183e24a7b08c230ac230ac231ac1708c1708c2b08c170cca70505f08c2b08c170cc1708c1708c5b0ac1705c4f12c4f12c4b12c5f24c4f2a0271035d86619866198ae420b60b8660b866198665382e1982ebf8662a09e0b94e1982e1982e2d8562d82e0a06e2789627a56258966d9262791811881c2 = true := by decide +kernel
theorem c43 : R 43 5 0x182e0b86e0b85e121e60f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0b8660b94e0f82e0b83e0f82e161de0f82e0b8660f82e0d83e0b82e0f82e1b8560f86e1786e2d83e0b82e0f82e0f82e0f9460f928519664d9260f91e0f9560f882eec1705c3705c2f090eb07c1705c2307c1707c1705c3705c1707c1707c1707caf05c2307c171cc1439c1f05c170b0e309c8705c2307c1837c1f05c170bc2b0dc2b07c3707c2c36c1f05c1707c1707c1707ca307c9427cb01ec9307c4307cff07c498160f83e0f83e0da960f83e0dac61b86e1397e0f83e1383e5f8960f89e0f89e1383e5f8860f89e0f89e0d83e0f8360f84e0f83e138560f89e0f89e1383e5f9960f89e1383e0f82e0d8361784e1383e0f82e1383e0f82e1383e0f82e138361383e0d9061386e0d86e1386e0d9061783e1783e1783e1783e1383e0d83e1383e0f89e1383e0f8961383e0f89e1383e0f88474c1f07c1f07c1b07c1b0dc3709c1f09c1f07c4f09c1f07c4f09c1f07c1706d4b07c1f06cbf07c1f09cbf07c1f09c2b2fce307c4f07c4f09c1f2fccb07c4f07c4f06c1b0bc2709c1f07c1709c1f07c1709c1f07c1709c1b09c1f06c8309c3706c3709c1f06c370bc1f0bc1f0bc1f0bc1f0bc1f06c1f09c1f07c4f09c1f0acb709c1f07c4f09c1f07c4e2160d8360d8ae0d8ae0d8306b84e0d84e2583629848698362984e0f8360b8362b8362a19eaf8360d84e12196138560d8a062186138b05f87e0d8a6138385c16e0d82e0d90e0da7e17a8613a7e138962b8960d8a62a1661215e2a1560d8a62b87e13836138fe0d896138e60d87e1386e0c14e178961614617cee1613e1783e161361383e2c0861383e258961383e2d87e138384a1249c = true := by decide +kernel
theorem c48 : R 48 6 0x305c1704c1704c1316c1f05c1f05c1708c171ac1f05c370411707c1707c1705c1f05c1708c171ac1f07c1708c1304c1f06c1b16c1708c1f0dc1f05c130ac1444c370dc1f05c1f05c1f07c1705c2308c1f12c1f12c4b12c3724c1f2ac1f12c1f1060584611846118461185611856118460b8460b8461184611846118d6158461182e1182e198660b82e11856158461182e0b8661982e1182e158460d8660b8461185619826098560b82e0b9460b92e0b896281662d9260b9560b882c6c1705c3704c1304c5b07c1707c1707c1705c230dc1705c1f05c1f05c1707c1708c1443c1f13c1708c171ac1304c2706c1b0ac1708c3704c3704c3717c130ac1f07c1707c1707c170510b05c2308c1f28c1f250ac2ac3719c1f1bc1f12c1f0f5f184611846118461184611856118460b8460b84611846118d611846158461182e1182e198660b84611856158461182e1182e358461182e1182e118460b8660b846118560b8260b8560b82e0b8860b87e0b8862987e2d8c60b8860b892dac2b0ac770ac770ac2b08c770ac7f0a10704c2b04c2b1dc2b0ac770ac2b08c770ac130910304c830ac383fc2b08c770e0fb0b0f704c2b0bc171dc2b04c4f17c131dc1313c7705c2f0b0db20c4b20c4b12c4b20c4b2007f23cab20c416d6158560985609856158463b8561586e1586e1582615856098564195e158461b8561b8262d86e1585609856158463b8761b8261b8561b82e098561b89e2f86e0986e278ee0b86e1b8b61b8861b87e1f87e1b886418c61b8de1b892d0 = true := by decide +kernel
theorem c54 : R 54 7 0x60b82e1b82e178489d83e0b83e0b82e1983e0b82e198360b82e0f82e0f82e0b8660b94e0f82e0fafe0b8661624e0f82e0d83e0b82e1983e0b82e1983e1b83e0b8588185e1586e2d83e0b82ecf83e0b83e0b83e0b8287383e5183e7a196581164983ecac5b05c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1f13c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3716c370ac1f05c1f05c1f05c1f05c1f28c1f250c72cc3724c1f2a5658461185611856118d60b8460b846158463582e1182e1994e0b89e278561182e19828878460b8562d8560b82e2794627890619662f926279500f881d6c1b07c1b0dc3709c1f09c1f07c4f09c1f07c4f09c1f06c1b0bc2709c1f07c1709c1f07c1709c184dc2706c2707c1b20c270dc1b0dc2706c2f07c2f07c2f07c2f07c270bc1f0713307c1705c6b2fca02fcb352c932fcab2fc956361b89e298be2f8562783e2783e278a6298563f83e0b83e2825e1586e0f9060f86e0f83e0f8566f8989582e3589e659461f8f6698ce658d80d89671879e0c1704c1304c1308c1308c1705c1049c3308c1308c1306c5308c1f04c1307c1708c1708c1307c1708c1708c1304c1308c1308c330ec103ec1306c530ed503bccc38c1b28c1b25c1848c1b4fc1b3106f2a50182e0a23e0d8660d8660b82e0d82e0d8360d8660d8660d84e3f866098260d83e0b8660b8660d83e0b8660b8460b82e0d8660d8660c1ee1d8260d836db8360d8360c1be139461392e1223613a7843926139528a = true := by decide +kernel
theorem c61 : R 61 6 0x315c570bc570bc5715c230bc5721c5458c2f15c7715c2f15c570bc5f15c230bc570bc5715c771dc271115f15c230bc4456c2f1515709c2f05c2f16c2f05c171dc2f0b14b0bc771bc771bc6f1bc7718c7719d432ac431056582e0b86e0b85e122a60f82e0b83e0b83e2f82e1186e0b82e0f82e0f82e0b83e0f82e3983e2f82e1182e35858a783e0b82e1382e3983e0b8361183e162960f86e0f8be178560f89e2783e3783e378de378c63383e5583e2183e7eb4304c5b04c1304c2f04c3716c1308c3716c1308c1304c5b04c130dc244ec370cc1308c5b1ac3717c3717c1308c1316c130b11f0dc5b04c230dc5b04c230dc130dc3304c2b161070dc5f05ce704c2b0bd1b0b0f30bcd70b0eb0d1470dc9435cb30dcc41dca99060b82e1b82e098262d83e0b83e0f82e1186e0b82e0f82e0f82e0b83e0b82e1182e3583e0f82e098260f8360f82e098460f82e0f86e0f82e098560a2861b86e0f82e0f82e0f83e0b82e118460f8960f896258961b9260f9560f8960f882e4c1705c3705c1704c1316c1f05c1f07c1708c3705c1707c1707c1705c1f05c1707c4f05c2304c1307c1b07c1707c1705c2307c3707c130dc5f04c2b07c1f05c1f05c1f05c1708c2307c4307c9434c7b0dc6707c6f07c4b07c416360b82e1b826098262d83e0b83e0b82e1183e0b82e118260b83e0b82e0f82e0b8460b8d60f82e0e27e0b846098260f8360c22e0b8460f82e098460f86e0f82e098561b8b61b8560f82e0f82e0f82e0f82e0f9460f92867abe1b9260f952e4 = true := by decide +kernel
theorem c67 : R 67 8 0x305c170dc170bc5715c1708c1707c170dc1705c1f05c1f05c1707c1705c2305c6b07c1f05c2f11c1f05c1f05c1b08c2705c1f0bc1f05c2f15c145ec1f0dc1f05c1f07c5f07c1707c6f07c6f1bc6f1dc6707cab07c6f07c415e6118462f846158463582e118be118561182e118d60ba0e29846102e6118e62982e2b8be2f82e0b8be378be378de378be339565589e206bb08c2317c230ac231ac1708c1708c2308c6b05c2305d0714c2308c145bc231cc5305c5717c2b05c1717c6f17cab1bc6f17c672acab13c40dc61b8be298be2f83e2f82e2f82e2f8a62983e0b82e0b82e0b9ce0f8ee0f86e0b86e0f83e0b838bb9a6378de379a6339565599621996366bb08c2308c2308c2308c2308c2308c2311c2304c2308c2308c2308c2308c2308c3308c2304c530ec4705c2308c131cc2308c2308c2b11c2304c3b0cc4456c130814f33c531bc531bc5318c531bc5318cab2ac431053d82e0b8360b85e2b8ae0f82e0f82e0b8460b8d60f82e1b830b983e0b83e0b8460a2de0f82e0b8460b8d60f83e0b88e238361182e1382e0f85e0f82e178ae0a2d60f86e0f82e0f83e0b83e0b83e3783e378de378ee3383e5583e3783e20b9308c2308c2308c2308c2308c2308c1708c1708c2308c2308c231ac2308c2305c2305c2308c1705c1308c2b08c2305c1704c5308c2306c2305c1304c3315c2b04c1705c171bc171bc170fc531bc2b19c172ac171053d8260982609826082ce138260b8260b8be0984609826398260982e098e60b82e098a60b8be09846398d60982613826098a619830ab8360982e2f8261184e13b860b82e1382e0b8de0b8de0b8de318ce559562d8862d8dab2 = true := by decide +kernel
theorem c75 : R 75 7 0x6278561d87611846098462789e1d8461d870e3876098262988e1d856278460d8460f89e1d8263f84627846158561d8761d88e11840d5826119f0cc30ea9826218261f826318261f826300de4698b04c1304c2304c2304c130ec3870c1b04c1304c1308c1314c5339c1304c5306c1304c1314c131cc130ec2b04c2306c1704c5304c531cc3b0ec1b04c1314c1317c1069c1304c1860c1b1cc431cc3f1cc6f1cc3f18c672acab1fc416860d8360d8361d870df8560d84e0d82627836118360d8fe1583615836298f8dd8260d8fe0989e0d8463f8d61d876158560d8a61383615836083460989e1d84613848cb836198a60989e1382e2d8862d87e2d87e318ce2d8d8358961587ae4c2f13c270b1b70bc5704c2b0bc3713c2f09c2c6cc2f04c8b20c246bc4c6ac2c691a309c2f07c170bc3717c2f07c4f1dc370ac2f0bc1f07c131dc2f0bc2c64c2f0b17f0bc8b10c8b0fc3f1ec8b18c8b19c8b2352982e0b86e0b85e1233e0f89e0b8460f82e0b83e0b86e0b82e0f82e0f89e0b8a60b9ce0f82e0b83e0f82e163360f82e0b8a60f82e0b848cb82e0f82e1b8be0f858c983e1b83e0b82e0f82e0f82e0f8860f87e1f8f6318ce0f9560f9560f882eec1705c3705c2f0918f07c1707c1705c1f13c1708c3705c1707c1707c171cc1462c1f05c1707c4f05c2305c6b0b18707c1860c1f05c1707c4f06c2307c3707c2c5fc1f17c2f0ac1f05c1f05c1f05c1707c4307c3f0fc7b18c6707c6f07d2b07009816118d611846118ae118b611856118d61584619846358be2f8fe158d6118ae102ce3f8662a2c62f850a99ae2f8c62f8de378de2f8c65595621881cc = true := by decide +kernel
theorem c82 : R 82 7 0x6118461184611846118460b8460b8460b82e09846118461184635846118460b8461182e118460b84611856118460b82e11846118460d8460b826098ae2b8260982e0b82e3382e3382e498a6498663382e498b620a7b04c1304c1304c1309c1305c1704c5305c1704c2304c131cc13041db05c131cc1704c1717c1308c731ac1304c2704c1314c338a1d305c1305c5f04c2309c1309c1704c1705c6705c6705c9319c6724c931cc431cc615462b8ae178ae178be2b846178ae178ae2b858eb84e178ae2b85e2f8ae118ae3585e2b8ae178ae2b8ee2b85e118ae1185e2b88e178ae2a3a6138ee0b85e2f85e2b8ae3b85e3b856178ee338ee3392649a86f7a8633a86498c620b1b05c170dc1707c1707c1707c1f05c1f05c1708c3705c1707c2b0ac1f05c1707c1707c5f05c2305c6b1dc3b07c1709c1707c1705c231dc770ac1f0dc1f05c770ac1f13c4f07c6707c6724c931dc6707c930dc430dc615461585615876158ee158561185e1582615856118ee158563b8563b856158fe1439e09856158262f9062f856438ee158763b8561c3861784e0837e1590e3b8563b85609858db8262f8ee1585e9d858cf858c785e8d906319061f87e3d906300ee46c0b14c5317c530ac7c73c1714c1714c5314ce713c5305c5339c1713c5f0a1c705c531c1bb14c146cc1717c1462c1741c4341c6f0fc7b18c6765c8f13c40f061b89e298be2f8562783e2783e278a6298563f83e0b83e2794e1586e0f9060f86e0f83e2794e2783e0e396658861f8f6698ce658d83989679879cc = true := by decide +kernel
theorem c89 : R 89 7 0x182e0b86e0b83e0b82e1182e0f83e0b86e0b82e0f8ae2b83e0b82e0f82e0b8460b8d60f82e1788e0f82e0f82e0d8461382e1785e2b83e0b85e1583e1b83e0f83e0b83e0b89e3583e3383e3392649a863383e4983e3386e20af30dc1741c1f161eb05c1741c1705c1705c8079c1f05c1705ce705c17431d705c3705c3707c1f07c1f98c6724c9319c6724c9334c4334c64dc6118462f846278460b8460ba0e29856118d60b8463582e11856103c6118e6298ae2b8be2f82e0b8be338be499264996e33926498be206bb08c230ac230ac2315c23161eb1fc2308c6b15c231ac5f08c2b1ac2315c2076c7f15d9f15c5f0ac2b0ac5f19c5f19c9324cb719c9324c6310385846118be1182e1182e1182e838a61184635856118d60b846158460a3be118e6298ae2b82e2f82e0b8be338be499264996e33926498be206e308c2308c2308c2308c2308c2311c23041e70ec2308c2308c231ac2308c2308c2308c3308c2304c2311c1708c2304c7308c2308c230ac4708c130ec476dc4704c3b0ec3b14c6714c6714d3714c930cc6724c9318c415460b82e0d82e1382e0f82e0f82e0b8460b8d60f83e0b86e0c3c60f8ae2b83e0b8460a3be0f82e0b8460b8d60f82e1788e0d8460b84e0d85e178ae178ae17856138360f83e0f82e0f82e278d60f8ce0f8ce49926a18ce0f9260f9261b882e4 = true := by decide +kernel
theorem c96 : R 96 6 0xc5f17c3b0ec388dc3b0423311c5f0ac3b0ac3b08c230ec3b06c330ec1317c2304c230dc270ec1314c3317c230ec3b0ac1b0ec4708c3b0421b3ec1b06c1b11c1318c1349c108bc1327c1318087364d98260982609826098a6284560d8260d826098be098460982629826098361c44e098262982627826118a63582611826298761d836098360982609826118a67c4160989e1d90e0d82e0d866398863992e3993e398ce218d84189629882dac1304c1304c1316c1308c3704c3704c370dc131fc1304c5b04c5f04c230dc2488c3704c5b0dc130421f04c230b21b0dc1306c131fc2f15c1317c3705c170bc2c81c3704c3705c3705c3719c3719d372cc3719c6719c341fc83105a185e138590b8262f85e179110984e1785e2b8261585e1585e1783e0b859078261385e1641613826178be0985e2f85e1785e178590383e1b8be0f8260b85e1783e0f83e1782e1791631916923e65991101916319164caa305c1704c1704c1316c1f05c1f05c1f05c1708c3705c1707c1707c1705c1f05c1707c4f05c2305c6b04c1307c1b07c1307c1704c2307c3707c1704c1704c2b05c1f07c1707c1707c1707c4307c3f0fc3f0dc6707c6f0703f0dc41686098260986609866098e6098e6383fe09826138260b8e60a3f6098a60b86e098be09866098663994e098a6098a609820fb82e098e60b8b6098a60b86e0b9a6098be098e61994e098e63993e098660993e138ae098e60b8e60b93e098a619ab6098b6098e60b82e0da6e0b86e0ba0e098a6398c75a3e60b8b6098a60d906083de1387e098fe0b86e1386e0b8e6398c60b86e398bc9c = true := by decide +kernel
theorem c102 : R 102 7 0x6158561d8712d8ee15856118ee1585e15826158ee158ee158ee57856118ee158fe144ae0985615826418561d846158a63b84e084a609876178ae3b8561785927826278be0985e418f6418f6599264187e418de598961587abcc2b0ac1304c7304c2b0ac2b05c2b05c5f0ac2304c2b0ac2b0ac170ac2b05c1704c1717c2b08c2b1ac130ac1706c1704c1717c130cc771dc3704c1717c130ac2b1ac270ac2b05c7b05c7b05c930dc6f0acb316c430ac3d5960d8360d836438ae0d8ae2b836118ae0d8560d8360d8ae2b8ae2b8562b8d60d8462b836198a925856158362b8362b8660d8662b83615836178ae11b3e0d8561785e2b85e1784e15856158f6158f62b926a18de2a1562b8961f87ad0c5339c5314c530ac5305c5305ce741c5f14ce713c7c91c1714ce705c530a23705c531c22b14d3885c1717c1713ca741c6741d247fcb318c6331cdb17c40f56298be2f8a62f86e144861b8be2f86e2f8a62847e3a4661b8b61b8be1b8a61b9062f8d673af10986e2986e1b9a64a3f63d9a6338863611e259e62075b0ac2b1dc2b1dc2b0ac7f0a2471dc2b0bc2b04c2b202430ac870ec2b0ac770ac2b08c2f0ac2b04c4f0ac331dc2b0e23b1dc2b0ec2f09c1089c2b21c770ac770ac1316c2c88c2f4ec2f04c4f1dc170bc171dc5720c6320d247dcb320c6022cd97c60982609846098a6098260d8260d826098a63847e098261182611826098a60d8711d826098a6098261d856098460d82e09846098a6398761d83609826298262f9f107826098360d866398c639a4e398c63993e318c6639b629882d0 = true := by decide +kernel
theorem c109 : R 109 8 0x308d5b08c2308c8708c7308c2308c230828b0cc2356c5339c2308c230cc309dc531426f6d2671425b1cc8739c9f39c7b29cb31ec6f2cc4b0fc40e660d8360d836438ae0d83611866158360d8362b8ae2b8ae0d8ae2b8660d8462b8d6158560d8ae0d8ae0d8ae19836198a9498560d85e178ae2b8ae178563b85e158ae158be1251e158f6158f62b926a18de2b8962b8f61f882bcc2308c230828b0ac2315c2317c230ac2315c231ac5baac230ac230c2731426b15d9f15c5f0a2570ac5717c7b17c7b2cc932dc7b2cc4b0fc40e161184611846ad856118ae118be1184611856118d61450e11846118ae198e6298ae2b8be158562a4962f8f62f966539265b8de599661f881b8c5314ce717c5f0ac5f05c5f05c5f17c2b13c7f05c7305c531dc770dc8305c532bc5ca0c170ac170a27f1727b41c7b13c9338c6f2cc4b0fc3f17c78eb619866198661984619866198613b836198361983619866118661186619836224e60d866198363f866238ae198460d8b6198660d8660d866198363f8262388931871298360d8fe3d8fe3d90e5990e598f63790e2587e20acb04c1304c2304c2304c1314c509bc1b04c1b04c1304c1308c531ac1308c1304c1b0e26b04c1314c131cc130ec2b04c5304c5704c3306c1304c1304c5f14cf897c130ec1306c731ec731ec7327c7324c7b1bcb312c53105658ae2b88e224ce178562b846178ae178ae2b8ee2b85e2b85e158ae118ae3585e2b8ae178ae2b8ee3b8ae178462b846178ae17889318712f8ee1585e1585e2b8ae3b859278ee178ae3b8f63b8f659926a1abea18f6a19661f882c6 = true := by decide +kernel
theorem c117 : R 117 6 0x315c54afc2b04c2707c1715c5709c570ac1b09c7f09c2707c2f07c17112bb0ac2f0ac1b15c8709c2f15c2709c2f15c5704c10adc2cacc1f04c1707c2b05c2709c1f09c24a7c1f07c2705c2f28c2f0f1f324c2cabc2f0fc2c2858d8360d8360d88e225562b82e0d8462b836138360d836438ae0d8ae0b8ae57836118ae0d8664254e158364388e238ae0b82e2b82e0d86613836238660d8462b836125461382e2b82e138494f856518561f8563c3de49856218563613624b9305c1704c1704c1316c2b05c1f05c1f13c1708c3704c530ac170ac1705c1f05c1707c4f05c2305c6b04c130ac1b07c1704c1704c2305c1f0dc1f04c1f13c130ac1f07c1f13c2b05c171ac1f10c1f0fc5b1ec3718c1f1bc1c10c17105b58360d8360d8260f8260d8360d8ae1385613856098260d8a60f84e0f82e0d8361784e0d84e2b84e09836198260986e0984e13bce1584e1384e0d8260b84e5184e1f84e4985e378485784e2496305c170dc1304c1316c1f05c1f05c1708c1f05c3705c1707c1707c1705c1f05c1f2dc1708c1f05c230529b04c1309c1b06c1716c1b16c1708c3704c3717c130ac3704c1f05c1768c1f05c1f07c1707ca307c3f0fc7b0dc6707c6f0700f07c497c6098b6098b6098be2d8be098be2d8be098e6098e6098b6098b613946098b60b83e0b9960989e2d89e098be098be2d8be09826098262d82e098b60b83e0b9960989e0b8b6098a6098a6098e6098a6098b613856098560b8b60b8be098a62f8d6098260b8360b86e098a60b8e6098a61785e1b83e098560b8b6098560b83e1383e0b8b61252e0b8b60f89e0b8b60f89c74 = true := by decide +kernel
theorem c123 : R 123 7 0x6098260984609846098a6098a60d8260d826098260984609846098260d8717b826098a6098e60987615826298362b826118262f8a60d82609821698262f826299f15d8261d8260d8e6518e61f8e61f8e64f87e37a7e258a620b1b06c1b06c2306c230ec38bcc2b06c2706c1306c1b08c1b08c7f1ac2b06c2b06c7f04c1b1fc1316c1b0ec2306c5309c5706c8704c4f17c2b06c10b3c130ec2779c2704c4f0ac7f04c2716ca316c3f16c7b27c9316c3f4fc4b1fc416860d8360d83609836298360b8360d8317784e0983629826098362983e1383e098360d85e138260d8a6098260c5d60d8261384e1583e1383e0982e0d8360d82e139461387e13926178de138961212a6cc1b06c1b06c8709c1b15c1b15c5706c2315c6b09c1b06c1b15c5715c5706c33152e715c3306c2315c6b0ac2b06c2706c5706c570cc1b0cc54b8c2706c2f0bc570bc570bc2b1dc2f0ac2b09c5b09c5b15c2b28c2b0fc5724d431bc5712c572cc3f1061986619866118661186619866158260d866158261984619846198d6158661583643826198661585619866118661185615836438260b8560d82609866098262b8ae098560982e0d866158f6158f6158f6399262d8de2a16629882c6c330cc1304c13042df04c2b0cc3304c3304c10b6c1304c1b20c2b04c10b5c130cc230cc13042d3112cf06c3309c1304c1314c7704c2b04c1304c1b16c38adc2ca8c1304c1b28c1b0fc18b2c1b4dc3f1bc1b1252984611846118461584611846118461058e19846098461184611846158465784611846118662258609846118461585611856118462388e098462382e118460982e1d856198460987666566298862987e298f629886298c6218d853892da = true := by decide +kernel
theorem c130 : R 130 7 0x60d8360d8260983e0b8360d8362b84e0d826098362983e1383e0b8360d85e138ae0d8362b8ae0983629826098319186e0984e0d8560f84e0f83e0f826278360c63e139461387e13926178de138961263280c1304c1308c1314c1304c530ac1306c1304c4f04c2304c130ac1b1fc1b04c5304c5316c4f04c3304c530ac2b06c7f062ef04c330ac1304c1304c5b04c2309c2704c4f0ac8704c5306c1716ca316c3f1cc9316c6c33c495961184611846ad856118ae118be2984611856118d62b846358b6278be158462b866398a62b8ae2f8562d8ae2f9462f8f6539265b8deaf8961f881ccc1b06c1b08c1b08c3b0e3170ac1b09c1b04c4f06c3306c7f06c231fc6b0ac1b09c1b1fc131fc5b5fc1b0cc3b08c38bdc2b1fc2b1ac1b1fc2715c1b21c2b06c10b6c130ac38b0c2779c2704c4f0ac871f2a704c1709c1716ca316c3c7dc9316c3c32c498b609826098460984609826298560983609826278261182619826118a635826098560d8fe0982e2c6260984609866098a6158560d8fe0d8a62a5ce098660d82609826098b6098461384e0989e1590e0982e0d82e285362d9462d92e399262d8d8621830cc130ac1317c1304c7304c1309c1305c1f04c4f05c1304c5304c7304c8304c5b09c2b04c2b04c5316c6b04c1305c1b05c3704c5305c130bc2f0dc5b04c2b05c130ac58c3c1707c2707c170930b1630705ca305c930dc6c2ec4b16c3d6d61b89e298be2f8562783e2783e278a6298563f83e0b8a63589e1586e0f9060f8a60f83e0f8566f8998183e0e5fe265f6659461f8f6698ce658d85b89627879f4 = true := by decide +kernel
theorem c137 : R 137 8 0xc1b07c1b0dc3709c1f09c1f09c1f07c4f07c4f09c1f06c1b0bc2706c530ac2707c1709c1b09c1b09c1f06c830734709c1b0bc2f07c2f07c2f0ac2f06c1f09c1f09c1f09c1f09c1f07c4f2fc970fc3f52c672fc6f2fc4b2fc9707c416d60b89e0b89e1b826098262d8560b83e0b83e0b8262982e278561582e0b83e0f82e1189e35826098560d836298560f82e1186e0986e0983e1b83e0f83e1582e0f8560b83e4b83e1f8b63d86e3383e3783e4b82e20a7b08c230ac230ac231ac1708c1708c2b08c171ac231ac171ac231ac2b08c870cc1708c170ac5f0ac1705c4f25c4f0fc3f1ec5f19c4f1bc9712385826098264182627826098b6406860d8260d8260d8260867e0989e098219d9119b83609836098564583e0986e0d83e0986e0d8260d83e0f8360991644656458263b8360d906b192e1f8f6b19eeb18ce1f8deb189641882b2c2707c8b0b3330bc2b07c4f0bc1f0bc1f07c2f07c88cbc2f0ac1f05c2f07c270bc1f07c2f07c170bc1f09c370bc270bc88cac2f09c2f07c2f07c2b2bc2f07c1f0bc2f07c2f0bc1f2fc970fc7b49c672fcf72fc3f2fc9707c416361182e11856578460b8660b83e0b846118660b8d60f90e0f82e19846198460f8ee0f8465783e0f9e64b87e3d9e6339e621b0e3792e246bb0cc170cc332dc1f05c1f05c1f05c330cc1f21c2b05c6b07c1707c3307c3307c830ac4f0ccaf07c1f38c970fc7b38c6761c6f38c3f25c48dc6098a60982629826118760983609826298261182611826118a6ad826098361c62e09826298262f8e62f8261182629846ad826298761187179836438261983609826085be098be098462858e7c57e098561c556098b60d8b63864e3987e383fe1f8d86b89320 = true := by decide +kernel
theorem c145 : R 145 7 0x6118565784615846158662a6ce298565784615846106c6a06be4185619846298ee19846298eea66a67992e518f679886798ce218de51891b8c2707c1f0bc1f0bc2b07c4f07c4f0bc1f07c2f07c1f0bc1f2235b0bc2b07c170bc1f09c2f07c1f0bc1f0bc1f09c370bc270bc88d5c8b223530bc1f0bc2b0bc1f07c2f0bc2f0bc1f2fc9728c7b18c672fd932fc432fca307c416360d83e0f8360f84e0f83e1383e0f89e1383e0f84e0f8360d85e1384e0f83e2784e0f84e0f82e138361386e0d90613836138364185e0f8361585e1783e138361383e0f97e4b9463da963397e3797e2197e2583e20a7b14c5f1dc5f0dc5f0dc5f17c5317c531d34b0dc5b0dc5f1ac3714c37203430dc537533320c532bc370dcb734dcf0fc7b34d270fc6f25c4b17c40e660d83e0d86e1b84e0f83e2783e1383e0d8361784e1383e1383e0d8a61383e0b84e0d84e0d84e0f83641839a784e0d85e1783e1383e17856178360f84e1383e1383e1383e1596e5f92e1f8f6a58ce5f8de5f8965f92e0f882bcc1313c1317c1304c1314c1314c1b04c1b04c1304c3b0ac1314c1b07c1313c1307c1313c1317c5f0ec3b06c1304c1308c1b04c130433b04c133e32f04c1308c1306c331cc971cc3f1cc3f1cd270fc6f25c4b14c414f60d89e0d89e0d8361d871a58560d84e0d8260d876298362984e0f8360b8260f8361989e358761d8562789e1383609836198560d8219b8260d84ef384e09856438261590e2d92e2d87e2d87e938ce2d87e4b8963f882a8 = true := by decide +kernel
theorem c152 : R 152 8 0x314c4f0ac4f13c1f13c4f07c4f14c530ac7ce1c1716c4f0ac3707c830dc532bc1f07c1f0ac1f07ccb25ca328cd319ccb1bca312c4f1035d8fe2789e1589e0f89e2783e278e9c5856278fe0f82e0f89e1586e0e6ee418e9b383f5183e0f8560f83e65a16518f6318ce658865189627881c2c3713c4f07c4f0ac4f13c1f13c5314c2b1fc1ce0c1707c4f07c3707c830dc532bc1f07c1f0ac1f07ccb25ca31ecd319ccb1bca328c4f103718262782627826098a6098260d871c5826098a6098261d856098a60d83e0989e0986e0989e098be2f8761d836098260983609826086de09826118a1b1a21ad826098260d8e64b8e6318e6518e63188637946258a620aa306c4f06c4f1fc4f06c1b1fc2b06c2b06c7f04c1b1fc1306c3b14c1b14c2707c1b05c1307c1b13c3b0ec2b13c4f09c1b04c1b0ac1b0436b04c38d7c2755c2704c2b04c2716c9716d9316ca318c6716c4328c4b1fc415460d831c38360f84e0f83e1383e0b839c184e0f83e2783e2784e0f8360d85e13836298561383613836138361383e0d9060e6fe138364185e1783e1783e17856138361384e1383e1383e0e6f65f92e51946a58ce5f8de5f8965f9460f882e4c1713c1713c1713c3705c170ac170ac1705c1f05c1707c1704c5305c4f0ac2b05c1707c1f05c4f04c130ac1b06c530ac1305c3704c3704c3704c2b07c1f07c2b07c1f07c9707ca316c7b0dc6707c6f07ca305c414f609826418261b8262782609836166ee0d8264183609821b982627826086de446d60d8260d8264583e0986e0d83e099060d8260d83e0f8361b8263b916446ae0d8260d836b192e518f6b18c6b18ce218deb189641882a8 = true := by decide +kernel
theorem c160 : R 160 8 0xf3c270ac20f2c10da334f12cced218690f4456098260982609826398b1e186e0986e0986e2d82611826098b6098261b849df86e098b61b89e0984609821dd859db86e0986e2d8261186e0986e0b82e09826158b617859cf86e0b85e0b86e198661b8c61b9e9659661b8ce318c61b89641882f8c2709c2309c270ac1b09c8709c2709c2306c2709c2b0ac27093ab09c270b3b30b330af2670b2170b39b0b19f0b0f0b962382e1182e0a741ac659d657106728cc1d88cc2706c24eac2709c24e93a309c5705c2309c1705c170b3570b328ad2630b39f0b2070b3930b1909b60b82e1b82e17849cd83e0b83e0b82e0f89e0b8461b82e0b83e0b83e0b82e0f82e0b83e2783e2782e19859cb83e0b8360f82e0b83e0b82e1983e1b83e167260f8be1b8560f82e0b83e0f82e0b83e0b82e0fb260f9e957ab901bde0f9560f91e0f8830cc1b07c1f06c1f09c1f07c2707c1f09c1f07c4f07c4f09c1f06c1b0bc2709c1f09c1f06c5309c1f09c1b09c1b09c1f06c830738f09c1b20c2f0bc1f09c1f0bc2b09c1b09c1f09c1f09c1f07cbf25ca31ed4b19cbf1bcbf12cbf10c1f105c982e0b86e0b82e098262d83e0b83e0b83e0f83e0b8461b82e0b83e0b83e0b82e0f89e0b8460f82e0b8260983e0d83e0b82e1183e0b83e1b86e2f8261583e0983e0b83e0b83e0f82e0f8860f9294b8f61b8ce0f8de0f8860f892c6 = true := by decide +kernel
theorem c168 : R 168 8 0x308c2308c230ac2308c1708c1708c230ac2308c1708c170cc3308c2305c3305c1305c2b1cc1705c14e0c1501c50b9c5877c145bc14fc35d82609826098560d8fe0b8260b826158220182e0982e098e60b826398761d82e0982e0982e1582e1582e0b8e60a6fe0a689745c62c7fe0a2d60a221d6c1705c1305c1304c5b07c1707c1707c17073fb05c230dc10fdc1f05c1f05c1707c1708c14fcc1f13c1f13c1708c1304c1f06c1f04c2305c1b05c2b07c3707c130dc5f05c6b0dc2b07c1f05c1f05c1f05c1f05c1707ca307c9425cb30dc9307c6f07c4b07c419560b82e1b826098262d8560b83e0b83e2782e1186e0b82e1582e1582e0b83e0b82e0f89e0f89e0b84609826158360d8a61582e098460b86e0986e0983e278261583e0f83e278560b83e0b82e0f9460f87e2d8f61b9260f87e0f8960b882e4c1b1fc1b0ec1b0ac7f06c2706c130dc1b0ac1b1fc2b06c13063eb04c1b1fc38f8c1b093cf04c1b09c2b09c24eac58fbc58d02dc9dc58f01b458c58413c184e19836127d61382619849ef861eb84e1382e398660b82e1384e166ee167c96c4e61677e1644616366162015ec1b0ac230ec230ec38f8c1b0ec7f0ac230ec20f7c3b06c10f2c1b0ac3b0ac7305c3305c28e9c10dcc10cfc10b5c10f6c10871ac57c103f3718361d871eb8761d856398560b8360c746086de08676087a6085a608770d42b6081f10e = true := by decide +kernel
theorem c176 : R 176 8 0xc1b21c1b11c1b15c1b09c1b11c1b21c5706c2706c8715c8711c5721c4709c1b15c570ac24fac274bc270a4270a420c528b0a2470a1cc4e058e161b89e3b852118562783e2783e278ea0d856278fe0f82e0f8fecf8561b839f383e1b83f3383e1595e2783e0fc7665a161f8f6938ce658de7ba5627881e0c3713c5317c5f0ac4f07c4f07c4f14c530ac7f0740705c1f0541f07c3707c8307c3707c1f07c2b37c1f2dc4f32c9725cb334c9332cab25c4b13c40eb6198362388e198662388e2388e0b8661982e198360d889eb9861c7161c8361c82e1c5ee1c4761c3889209954c1304c1304c1314c1314c1b04c1b04c1313c1308c1304c5304c1306c3905c1304c5304c4f04c2304c5f17c130ec3b06c1304c2308c1b04c13043d304c2314cf8ebc1313c3b21c1305c1b05c7318c730fc730fc7318c631812336c53105c988e0d846238460d88e4388e2388e238561184609836238361879e6187209871a587207871798711b870e0238245a306c1b06c1b0ec3903c2b06c2706c1313c1b08c1b06c7f0ac1b0ac1b1fc1306c7f04c4f16c4f06c330ec3b0ac4f13c1b09c1b06c3308c2b06c10f1c1313c3b08c2779c270ac871fc1313c2705c5b64c5b0fc5b1e22f4dc5b1b11b23c7f105dd8260b846098460d84609846198461982e1d822018360b8360c70e0c8160c5de0c3c6122e60c22e0c7e94a = true := by decide +kernel
theorem c184 : R 184 7 0x60f83e1383e4585a5585e0f85e0f83e0b85e0f83e0b85e0f83e0b84e0f83e1783e1783e0f85e0f83e0b83e5d85e0f97f1383e0b85e0f83e0b83a539125185e0f84e1783e0f82e1783e0f82e1783e1293e1784e1783e4589645b4e1386e1783e1386e1783e0fa461783e1783e0f89e1783e0f93398c1f07c2707c8b0b49b0bc1f07c170bc1f0bc1f07c170bc1f07c1709c1f07c2f07c2f07cbd25c1f05c2f07c17074930bc1f07c1707cbb0bc1f2f48f07c172248b0b48707c170bc2520c2f07c1f05c2f07c1f05c8b20c270dc2f09c2f07c8b12c891fc270dc2f07c1f5bc2f07c2f07c1f26c2f07c1f1375982e0b86e0a8f23a8e60f95e0b8d60f82e0f8960b86e0a8de0f82e0f95a3587e0b8d60f82a328c22f83e0a8b22a8a2268960b8d60e88a2183e2582a1f95e1b95e0f86e0e8762583edda460fb760e86a76c5317c5f14c5f0dc2909c3717c5f0dc5f17c5317c531d4130dc5b0dc530dc530dc80fbc532bc5f5e3b30dc770dc3734dccc9c9f34c6718c605106317c40f560982615826158363f82e0982e09846158263982e0982e098e60b826398761d82e0982e0982e1582e1582e0b8e60a71e0a699905262c8660a2f60a281e0c1705c3705c1304c5b07c1707c1708c4f07c1707c3705c1707c1707c1705c1f05c1707c4f07c4f05c2304c1307c1b07c170642f05c2307c3707c130dc5f05c6b0dc2b07c1f05c1f05c1f05c1f13c4f07c4307c94c6c7b0dc6707c6f07c4b07c418161b8a6298be2f8562783e2783e278a6298563e8160b8a63589e1586e0f9060f8a60f83e0f8566f83e0e8566592e1f8f669926658de4b89627881cc = true := by decide +kernel
theorem c191 : R 191 5 0x186e1b8361b8361b82e1aa1e1386e1386e1b8be1386e1b8be1386e1b82e1aa160d86e1b8361b84e16a0e1386e1b8b61b9761386ea59a61b8b61383e1b82e0d832819127f84e1b86e2d84e1b86e2d84e1b8327d84e0d84e1b83e27836418364186e2f916d79164d916d39123f84e0f9160f8364190624eb317c5f14c5f14c5f39c5d3dc3717c3717c3717c5f1ac5f0fc53164f314c5f0dc293bc37164eb0dc4f17c6b14c5139c7538c3716c3717c5310c3720c3741c8313da52bc3713c7537c8310c4d2c61b86e0986e0986e1b82e09826418361b8361b86e158361b86e158261b86e0986eb09b61b82e0986e0d86e1b8361b86e1586e5d8361ba961f86e158264186e0b8260984e0d8361b826158364186e1584e0f8261b8361b83e5b836098361b8263b83e258364186e2f84e1b84e1b84e1b84e1ae3b07c1f09c1f22c2d35c2f07c2f07c1f05c2f07c1f05c2f07c1f05c2707c1f0bc1f0bc1f05c1d34c2f07c1f05c1f2ec2f07c1f05c1d33c2f07cbf89c1f05c8932c2f094c70bc1f07c170bc1f094c30bc1f07c170bc270bc1f22c4b0bc1f22c8322da709c370bc1f07dcb0bc1f07dbb0bc1f0bc1f07009d660f83e1383e4585a5f85e0f83e0b85e0f85e0f83e0b85e0f83e0b84e0f83e1783e1783e0f82e0e9761783e0f85e0f83e0b83ed985e0f97e1f83e0b9125b85e0f83e0b85e0f84e1783e0f82e1783e0f82e1783e1386e1784e1783e449664495e1386e1783e0fa461783e0fb961783e1783e0e86b98 = true := by decide +kernel
theorem c196 : R 196 5 0x60b82e0b82e0b82e0982e098262d83e0b83e0b82e1183e0b82e1182e0b82ab582e0b86e08ace0f82e0f82e0b83e0b82e1182e5d83e0b83e1f82e118264182e0b83e0b83ab182e0b83e0b83e258260983e0d83e0b8261182e4d832af83aad83e1b83e0b8261586e2d86e1583e0b83e0b83e0b83e0ae8b07c1f06c1f06c370dc2f07c2707c1f05c1d55c2707c1f05c2707c1f05c1b07c1f06c1f09c1f07c2707c1f05c1d54c2707c1f05c1f2dc270acbf38c1f05c1b06c2f09c2707c1953c2707c370cc270dc1f05c8b07c1f09c1f06c8309c3706c370bc1f0bc1f0bc1f0bc1f09c1f07cb706c1f0754b09c2b07c4f06c1f07545f461b86e098260986e1b82e09826418361b8361b86e158361b86e158261b86e0986e1b82e0986e0d86e1b8361986e1586e5d8361ba967986e15822a18229f8260984e0d8361b8264d8329d86e2d8361b83e6d8261186e578361b83a9b8261186e579160f83e0d86e098ee0d906099061386e1386e1386e1386bc0c1f07c1b07c1b0dc3709c1f09c1f07c1709c1f07c170753309c1f07c5f06c1f07c1b07c2707c1f09c1f07c1707cbb09c1f07c170752f09c1f2fcd307c1706c1b0bc2709c1f0dc3309c1f0652b09c3707c1709c1b06c8307cb709c3707d0706c370bc1f0bc1f09c1f0bc1f0bc1f0bc1f06c370dc41d160982609826099060982e098262d902938360983641826158364182615826099060986e0982e098260d85a9183641826159028f83641ac61f826158228d8260b82608a2e44a260d906098560d906098564583e0986e0d9061b8be0d8260d9060f96e0d906098ee0f8864589644966458864487398 = true := by decide +kernel
theorem c201 : R 201 5 0x18360d8360b8360b8360cc0b00bfe13836138960d866138860d8660d82e0d82afcbee0d832f984e0d84e0cbde1390e0d862f5976138faf387e0d862f19060ca7e138960f8960d8660b93612bbe0ebb60d8660b8d2eaba61382e0b84e258361984ac18361984e0d84e6ca26249fa718362184e2498e2584e4d84f1784a2290220ff307c1f06c1f06c370dc2707c2707c1f05c2707c1f05c1d73c2707c1f05c1b065cb06c1f09c1f07c2707c1f05c1d71c2707c1f05c1d70c2707cbf0fc1f05c1b06c2f09c196dc296cc255fc595ec1f05c2706c2707c1b20c2707c1b20c1d6fc270dc1b0dc2f07c2f07c2f07c2f07c2f07c2f07c1f05c171076d82e0b82e0b82e0b86e09826098b60f82e0f82e0b8460f82e0b8460b82e0b82e0ab761b82e0b83e0b83e0b82e0f82e0b8460b9760f82e0f87e0b846099060b82e0f83e0b82e0f82e0e01e09826138360cb6e14b660f82e098460b8861b8261b866098561b8b6098560f82e0f82e0f82e0f82b8ec1f07c1b06c1b0dc3709c1f09c1f07c1709c1f07c1709c1f07c1706c1f07c1b07c2707c1f09c1f07c1707cbb09c1f2f5af07c1709c1f07c17075ab06c1b0bc2709c4b16c4b07c170655f0755b09c1b09c3706c8309c3706c8309c3706c830bc1f0bc1f0bc1f0bc1f09c1f0bc1f075a707c1705c99d160b82e1ab46418b2cf83e0b83e0b83e2182e3586e0ab360f82e0f82acb83e0b972c99760f89e0b8d2c788640b12c2b02beaf60b9361aa761b9061b8be418860f83e4d83e9183abaae2b782e219326c = true := by decide +kernel
theorem c206 : R 206 5 0x1a960fac61acde5f83e5f8960f89e5ecd60f89e5f83eb0c565ebce5f8960f9365eb5e0f87e5eccb3197ea597e71ac625a9669a961f97ea597e2597e4d97f1397a4797e5ecbb2ccae0e03e5d97262c1705c1705c1705c3705c1304c5b07c1707c1705c2307c1705c230dc3705c1704c8305c1707c1f05c1707c1707cb70dc1705c1f05c1f05c1707c1705c2305c6b07c1707c4f04c1307c1b07c1705c2307c1705c2307c3707c1704c2b0dc5b0dc2b07c1707c1707c1707c15a960982609826098262d90329826418260b90327836098364182615836418261582609906098260983e0982e40c960d85b2383619826159065d83629ac679826158262d8b73ebae0d896098560d906098460d8260d866098ee0d8a6098ee0d83e4586e0d8660f96e098ee40c860d8a61b8be098ee1b88645c664593645b5e448abfcc1304c1305c1316c1304c136ac118fc1b04c1b12c1308c1b10c1308c1305c1305c130463b04c13066358cc1b0cc130862f2ec1b1462b0fc130862707c114fc1b36c1f36c1308c171ac1988c1d87c1308c1710c1316c59835d306c4b04c230658b04c2306c1306c3304c4945c4b06c51404e704c4132c492dc9928c4122451f960f83e1383e4585b0d85e0f85e0f83e0b85e0f83e0b85e0f83e0b84e0f83e1783e1783e0b83b0b85e0f83e0b83b0985e0f83e0b83e6f85e1597ec383e0bcfb0784e0b82e1783e1390e16b0e0f82e1784e1783e459061783e45896458ee1386e1783e1783e0f9361783e0fa461783e1783e0fade1783e0f9361783e0fa461783e0ec1410 = true := by decide +kernel
theorem c211 : R 211 5 0x182e0b86e0ad1342d060f82e0f8960b94e0f8860b94f3d82afb83e0b83eb782e529764d83e90cfe1f82e52c8b1983b0abde0f8960b9360eb2e0b8860f86e0f9b291892829de1b8860fada698960f9360fa460e8c2488bab2c1f07c1b07c1b0dc3709c1f09c1f07c1709c1f07c1709c1f07c4f06c1f07c1b07c2707c1f07c1707cb709c1f2fccb07c1706c1b0bc2709c1f07c1709c1f07c1709c1f07c1709c1b09c1f06c8309c1f06c8309c3706c370bc1f0bc1f09c1f0bc1f0bc1f0bc1f07c1705c69a960b82e0b82e0b82e0b82e1b82e098262d83e0b83e0b82e1183e0b82e1186e1b82e0b83e0f82e0b83e0f82e0b83e0b83e2786e1b82e0b83e0f82e0b83e0f82e0b83e0b83e5b83e0b83e1f82e1182e358260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2d86e1583e0b83e0b83e0b83e0ae8b05c170dc1720c599ec1f05c1f2ec171ac1f10c171ac37055bb07c1707c152ec1f0f01b0fc818bc1d7ac1d71c172ec1d64c1710c1f0dc1f2ec8147c353ac3710c1f2ec1f6cc1f10c1d1649d83e0f83e0f8360f8361b86e1383e1383e0f89e1383e0f89e1383e0f82e0da960f83e0d97e0f83e1397e0f83e138565f9c60f82e0f9760f82e0f89e0d8361784e1383e0f82e1383e0f82e1383e0ccee138361383e0d9061386e0d86e1383e0d86e1783e1783e1783e1783e1383e1783e0ece60f82e0b8d3b6 = true := by decide +kernel
theorem c216 : R 216 5 0x182e0b86b5b9062cd660f82e0f8960b8d60f8860b8d64182e0f82afb83e2582e34b764d83b56d535382e359031d83af8b962582e4d83accace2183e1b83e6d9062586a7986e2183eb783e4d83e9183a36a0307c1f07c1307c1304c8304c1f07c17076a306c1f06c1f07c1706c1f07c1704c1320c1305c1f06c1f07c1b0cc1f05c1f2bc1b0acbf3cc1f05c1304c1307c11a7c2f09c1b07c1f05c1b07c1f05c1b04c1b0cc131dc1b14c130dc1b07c270dc1b0cc1f2dc130dc35a6c1b0ac1f13c130dc3710c2f07c2f07c2f07c2f077bd82e0b82e0b82e0b86e09826098b60f82e0f82e0b8460f82e0b846099060b82e0f83e0b82e0f82e0f96e0b8460b8d60f8be0f8be0b8460b8d60982e0b8260b83e0f82e0b83e0b82e1182e3583e2f83e2f82e118260983e0d83e0b82e1183e0b82e1183e1b83e0b8261586e2f86e1583e0b83e0b83e0b83e0af0307c1f06c1f06c370dc2707c2707c1f05c2707c1f05c2707c1f05c1b07c1f06c1f07c1707c2707c1f05c1f37c270acbf38c1f05c1b06c2f09c2707c19a5c2707c1f05c2707c1f05c2706c2707c1b0dc2707c1b20c270dc1b0dc2f07c2f07c2f07c2f07c2707c1f2dc1b07c1f6cc270ac1f13c1b07c1da476d82e0b82e0b82e0b82e0b86e0b85e12d1e0f82e0f82e0b8660f82e0b8660dcf60b82e0f83e0b82e0f82e0fade0b8660b94e0f82e0fa460b8660b8d61b86e0b82e0f83e0b82e0f82e0f83e0b83e6f82e1982e5383e2783e2782e1982e5385b1b83e0b8360f82e0b8660f82e0b8660f86e0f82e17896178561b8b60f82e0b8960f82e0f82e0f82e0a8cc42 = true := by decide +kernel
theorem c221 : R 221 5 0x60b82e0b82e08d860b82e099060b82e0f83e0b82e0f82e0f8860b82e1b82e0b826098b60f82e0f82e0f96e0f82e0b8460b8d61b82e0b83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82b84c1f07c1b07c1f06c370dc2707c2707cbf12c1f05c1f05c1fa4c1b07c1f06c1f09c1f07c2707c1f05c1f2ec2707cbd9ac1f05c2707c1f05c1b06c2f09c2707c1f05c2707c1f05c2707c1f05c2706c2707c1b20c270dc1b0dc270dc1b20c2f07c2f07c2f07c2f07c2707c2f07c1f05c171a70982e0b82b5f82e0b86e1b82e0b8264182e0b83e0f82e0b83e0b83e2582e0b86e0b826098b60f82e0f82e0b8460b8d60f82e0fd261b82e0b83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b846098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82b8ec370dc130dc130dc3705c1304c8306c3706c370dc2b06c370dc2b04c170dc1304c1b0dc3706c330dc2b0dcbb06c3752ce30dc2b04c1309c1b06c370dc2b06c370dc2b04c1f04c5b06c1f0dc1706c3307cb70dc2b05cbb06c3707c4f0dc2b05c4306c1306c3304c7706c5304c8309c3709c3709c3709c35db60b82e0b82e0b82e0b82e1b826098262d83e0b83e0b82e1183e0b82e118264182e0b83e0f82e0b83e0b83e2582e1182e3583e0b83b5d82e1182e358260b86e099060b82e0f83e0b82e0f82e0f8960b8460b8d60f82e0f87e0b8460b8d6098260f8360d8960b8460f82e098460f86e0f82e098561b8b61b8560f82e0f82e0f82e0f82c10 = true := by decide +kernel
theorem c226 : R 226 5 0x18262d82b7b8260b823798262d85e0f8260b86e2d83e4d8261182e3586e2d83b778261182e358262d8262d826418262d8262d9061b86e098b61b8b61b896098462d8d61b8b61b886098462d8d6098262d8260986e12d0e1b866098462d8d61b8be1b8be09846098b60985b0186e2d8261186e2d8261186e0986e19826158b62586e2f82e738261585e2585e4d85e2185a3b223166eb166e7166e316c3726c5b1ac35b7c5b1ac83166b320c5b0d68da0c372dc5b1a67b2ec371766f0fc5b1ac819463d865ff0dc4b16c9b0d59f16c430dc830dcb720c4949c4b0dc5d434f720c4135c492fc992ac41264715e60f83e0d83e0d86e1b83e0b82e1383e0f82e1383e0f82e0d83e0f8360f84e0f83e1383e0f82e0edb61383e0f82e0f9be138565f9c60f82e0d8361784e1383e0cdae1383e0f82e1383e0f82e178361383e0d9061383e0d9061386e0d86e1783e1783e1783e1783e1383e0fade0d83e0f9361383e0fa460d83e0eda3d4c1705c1705c370dc1705c1320c1705c1f05c1f12c1708c171ac1f05c1f10c1708c171ac1705c3705c1304c5b07c1705c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f0578183e0f8360f8361b86e1383e0f82e0f96e1383e5f8860f82e0d83e0f8360f84e0f83e1383e0f82e0f9761383e0f82e0ed9e1383e5f87e0f82e0d8361784e1383e0f82e1383e0cd961383e0f82e138361383e0d9061383e0d9060ed8e1386e0d86e1783e1783e1383e1783e1783e1783e0f82e0b8d3a2 = true := by decide +kernel
theorem c231 : R 231 5 0x182e0b82e1b82e098262d83e0b83e0b82e1183e0b82e1186e0b82e0f83e0b83e0b82e0f82e0b8460b8d60f89e0f89e0b8461b86e08e160f83e098b60f83e0b82e0f82e0f96e0b8460b8d60f89e0f89e0b8460b8d6098260f8360f82e0b8460f82e0b8460f86e0f82e098561b8be1b8560f82e0f82e0f82e0f82bcac370dc1705c1320c1705c1f07c1705c1f05c1f12c1708c171ac1f05c1dc1c1708c171ac1705c170dc1704c1316c1f05c1f05c1708c1f05c1708c3705c1707c1707c1705c1f05c1708c171ac1f13c1f13c1708c1304c1f06c1f05c1708c1f05c1708c1f0dc1f05c130ac3717c370ac1f05c1f05c1f05c1f0578186e1b8260bc9e09826418361b8361b86e158361b86e158261b86e0986e1b82e1ae060986e0d86e1b8361986e1586e578361ba961f86e158260984e0d8362586e158361b82611826418262d8360f86e0b8361b83e2586e1582e4d8361b83e2186e1582e1f83609836198263b836298263b84e1b84e1b84e1b84e1af5305c1705c1704c8304c5b07c1f05c1707c1707c4b05c2305c6b07c17076ff05c2305c6b05c1704c1793c1304c5b07c1707c1705c2305c6b07c1707c4305c230dc11adc1f04c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1704c23065a305c2307c1307c1704c2b0dc5f0dc2b07c1707c1707c1707c15f460982609826098b641836098364182615836418261582609906098260983e0982e0d85b4583619826159065783629ac6798261582609b560990608df644c0e0d906098560d906098560d8260d866098ee0d8a6098ee0d83e0986e0d8660f96e098ee41b8e0d8a61b8be098ee1b87e45c664593645b5e448f3c0 = true := by decide +kernel
theorem c236 : R 236 7 0x182e0af8e0d8660d82e0b8360b8360d8660d8660d836178360d83e0b8660b8660d83e0b82e0d83e0b8660d83e0d83618ebe0d836138861387e1387e1387e318ce12e2e13886139323ac1705c1b05c2f097c307c1707c1707c1705c170dc19efc1f05c1f05c33057bb07c1705c1f05c15ed7b307c1b0cc1f05c1b07c3707c3707c2debc15eac1f05c1707c1f10c1f0fc3f0fc6319c1f23c1f10c1de952985e0b84e16f463b8561784e1786e0b8ee1385bcf85e1784e16f33cb82bc985e1385e1784e3b83e0b8ee1b8561783e0b86e3b83e0b8ee1783e1785e458864587e1f8f6458c6458ce44e1e458864496276c2709c2f09c2de3c270bc25e2785e0c2f09c2f09c2f0977f0bc270bc270bc25dec2f09775dc76f09c2dda7670bc270b761d7c2f15c171ac2f0b75b05c2f0bc1705c2f0bc2f10c430fc3f0fc7b18c6318c65cfc8f10c415960b82e1b82e1784bab83e0b83e0b83e0b86e0b82e0f82e0f82e3982ba983e0b82e0f82e0b85ba783e0b8e60f82e0b83e0b8360f86e0f85e0f85e0f8860f87e1f8f6318ce0f9fe0fb960f88258c1f07c2707c8b0b74b0bc1f07c170bc1f0bc1f07c2f07c1f05c2707c1f0bc1f0bc1f07c17077470bc1f07c2f07c1f0bc1f2fc3f07c17227430bc1f07c170bc1f09c2f07c1f0bc1f07c170bc1f09c370bc270bc89cfc2f07c270dc2f07c1f0bc1f074370bc1f07db99f60b82e1b82b9ce6b9983e0b83e4782e0f89e0b8d61b82b9783e0b83e0ae560f82b9383e26e461f82e52e3b8d83e7ee2e0f91e0b83b8982e2183e1b83b8791e0f8be1b95e0fade7f83e0e0167f83eb7ada80 = true := by decide +kernel
theorem c243 : R 243 8 0xc330cc330cc572181b05c3305c330cc3329c570c809fac1729c33057bb0cc1716c15e7c15d4c1713c4313d0b0fc7b18c6713c412ec98d760b82e1b82e1784c0b83e0b82e1983e0b83e0b82e0d82e0b83e0b83e0b82e1982e5383e0b82e0b85bf383e0b82e1983e0b8360f82e0b83e0b86e1983e1b83e16eee0f82e0b83e2183e1f87e3d8c63383b9583e2183e4cacb05c170dc170bc2604c1f05c1708c1f05c1f05c170dc1705c1f05c1f05c170cc1729c1f05c1705c2df8c1f05c170cc1f05c1b07c1705c1f05c370ac1f0dc1f0b79b07c1705c1f10c1f25c3f1ec6319c1dc9c1f10c1f6c56584e1701e1782e1782e118561785e0f82e1782e1184e170161785e1384e1184eb8f6e11846178460f82e1786e2d83e1b83e1785c0385e17916219161f87e3d91633914019138f916219164c96305c25ff7fb08c21fdc17057f308c45fb7e9f97e308c1f05c2305c21f7c1f05c19f6c1f05c1709c2708c45f27b308c21da791d9cf9d3c4310c3f0fc6318c3f0fc6318741c6c43104b72649d82e0b8460b846118461182e0b8460f82e0f82e11846118460b8460b82e1182e358660b82e1582e0b8461183e0d82e0f8360b8460b846158660d83e1783e0b83e0b83e0b83e0b83e0f856218561f8561f8a633853eb8563783e24b430cc330cc230cc230cc3309c19f4c170cc170cc3308c330cc3329c330cc3305c3305c330cc170cc3309c2b0cc2309c4706c330cc1b0cc3306c1305c2705c7305c1710c170fc170fc7f1ec6319c1710c172651582e0b86e0b85e12f9e0f82e0f82e0f82e0b8360b82e0f82e0f82e1982e5383e0b82e0f82e0bae3e583e0d8660f82e0d83e0d83e1783e16ec60f82e0b83e0f8860f87e1f8f6318ce0f9fe0f8860f93276 = true := by decide +kernel
theorem c251 : R 251 7 0x1856158ee158ee15856118ee158fe1509609856098563b84e8d8ee15856118ee1582613a3609856158768d8761185e1d08e17aa60984e1782e3b8560982e3b8561782e3b8262f8ee1785e6b906219061f87e3d9063190631b5e3790624b9309c2f08c2b0bc2f07c1708c570bc570bc2dffc2f06c2309c2f0bc2308c2f08c1f05c230dc2b07c3707c2f0b8430bc2f22c4322c3f0fc7b22c6722c432273b22c4322c990e61382e0b82e0d84e1383e0b8460b8460f82e1383e0b82e1384e1784e1385e1585e15846138461784e1385c1784e138560d84e4384e1384e118361384e158561384bc584e1385e3185e2185e1f87e3d85e3185b9b85e2185e4cb1b0983f0983b09c2e0dc2708c2f09c2e0cc270bc2608c2f09c2f0ac272181e06c2f098170bc2604c2e037fb0bc23097d30b7cdf1c2df0c270bc2b0bc2b0bc2f0bc2de17a1e0c2f4e75718c630fc3f0fc7b18c61d273310c412fc996860b82e1b82e1784c1783e0b8460f82e1b82e0b83e0b83e0b82e0f82e0b83e0b82e16fee0f82e0f82e0d83e0b8360f86e0f86e0f85c1582c1383e0b83e0f8860f87e1f8f6318ce0f91e0f8860f8826cc1705c3706c2f0982307c1705c2307c1707c1705c2f05c1f05c170cc1729c1f05c1705c1f05c1705c2dfcc2708c170cc1f05c1b097bf05c1f05c370ac1f0dc1f0b77f07c1705c1f10c1f0fc3f0fc6319c1dcbc1f10c1f2657982e0b86e0b85e1303e0f82e0b8660f82e0f82e0b8360b82e1782e16fde0f82e0b8660f82e0d83e0b82e0f82e1b8b60f86e0f85bbd83e0b82e0f8860fa161f8f6318ce0ee8e0f8860f9324e = true := by decide +kernel
theorem c258 : R 258 8 0x309cd70988309c2f35c270bc270bc5b09c230bc2735c2f09c2f09dc33587b0bc261dc2f17c2708cd71ac2f35ccf0bcce19c2f09c2f35ccf08c2f0bc2f0b85f0bc5f0bc2b3584b0bd39d5c6318da70fc3f1eda718da71b4d712da7105b58e6398b6399ac3f0f60b8e60b8e6c58e6d182e3982e38ea66b0e60b8e60bb46c582c2d82e6b88621b763787e3d8c6329a625b762069305c170dc170bc261dc1f05c1f05c1f05c1708c3705c1707c1707c171cc15d4c2e1bc1f0686307c1705c1f05c1b08c1f0dc1f0bc1f13c2f0ac1f05c1707c4307c970fc7b18c6707c6f07cbb07c413661184615846158463582e1182e11856118d60b8460b8665382e118d6158460b8660b8460b8562f8560b82e278862787e1f8f62f8ce278da67891ccc1709ccf33c1308c1705ccf33cce1c86f04c2333c2307c1b07c1733c1f05c2306c2309c2733ccf0885304c3b338473e74f10c430fc3f18c630fc3f18c6310c6d32c4b10c41136098260982609826670d4338360983609826098e6c5b4609826c583609836090c60d826c599e09836098e66799e0d8260d8e60983427836678862187e1f87e3787e1f8c63298e258862093b08c2308c2308c2308c2308c2308c3308c1308c2308c2308c231ac2308c2308c230cc330cc1308c2308c2b08c2306c170cc3304c1708c2308c2306c170cc1305c230cc2304c3b06c1b14c4314c3f14c3f14c3f14c671fc6d30c496861782e1385c2f8261585e1b82e1385c2d85e09856178542b82c2909e178760f86e1b83e098ee1785e458864587e1f8f6458c6458ce458de4589645881e0 = true := by decide +kernel
theorem c266 : R 266 7 0x18761d8763f8761d8561d844a18d61d8749f2749b8261d8261d8761d8fc9925e1d8561d844958d61d8760924c918261d23e1d8763f8a46b14c4f8261d8fe1d8561d236151cc8b82c898660982e1d85609876098742af2bb78862187e1f87e1f21c858c63388636a3624d230ac2b0ec230ec3b0e9070ac2b0ec2308c3b0e9030ec3b1dc2b08c2b08c2f0ec3b04c2b0ac3b0ec5308c3b1dd5308c130ec1b0476b04c4304c3f04c6304c3f04c6304c6310c6f04c492261d8761d8763f8761d8747f87609876098761d8761d8747d8761d8247b1e60987477874758547387471876098560b8761d8fe3f87469136098744587428f23b38862187e1f8c63187e1f8c63188636a2e24a2b0bc1709c2e37c130ac2f0dc1709c2e36c130ac2f0ac2e35c1634c2704c1f06c2f07c171dc1b0ac131dc2f0ac1f07c2f0b7630bc2f1dc5722c4322c3f0fc7b22c6322c6722c6f22c4322c492c615854678646518c618561317c5d16e198645915c558ee15866158463b8760984c531444f8644d84e0910e0db6e198260d09baf8862187e1f87e1f87e1f8c6318c63388620a26248eb0bc1709c2e25c7704c2b0bc3705c270b89304c2b0bc2b0b88f0588a21c2f0ec770bc2b1dc131dc3707c2f0b75b0bc2f1dc5722c4322c3f0fc7b22c6322c6722c4322c4322c491861382e0b82e0d84e1383e0b82e0f82e0983e0b8460b8461384e1784e1385e1784e1784e0985e2d8461384613836130fe138be1184e1184c3584e1184e2f856138fe1384e178c6178861787e1f8f6178c6178de1789617882bc = true := by decide +kernel
theorem c273 : R 273 7 0x1856158561d8563b856158461785609856158ee158563b856158463b856158fe0984cad826158561d276158463b8561d20e1718e0985617a363b856098b63b8560989e2d85e16f0e418c64187e1f8f6418c6418c6218de41892c6c7e5ec7e5dc7f0a9731f96f1fc5b34c7f0ac7e5ac2b1fc5a5995716c7e5494e4dc7e378c316c7e25c2a177a1e0c6319c3f0fc3f1ec6318c431b527123c1856158ee1d8ee15856118ee158fe152d60984e098563b856158463b8561784c5d826158561d2663f25e158463b8747d85c5b8261585e0b8ee15826178262f8be1785bbf906219061f87e1f90631906338863790624aa30ac2b09c2709c3306c2659c3b09c131dc2b0cc2b08c770ac1309c2f09c330bc330cc270cc2f09c270bc2f099270c8f709c2705c730cc1705c2709c2f10c2f0fc2f0fc3f1ec2f18c2f19c2f10c2f124ed84e1385e1385cb184e1985e132bcad2ae1784e1784eb984c5d85e2d84e1985e1385e12f3ca524613866172047985c6d1661784e171260bb3e178661785e1782e0b85c2d85bbb8862187e1f87e3d8c6318c63388620a4624af30ac2b1dc2b1dc2b0ac231dc2b1fc2a54c130ac130ac770ac2b1dc2b0ac231dc170ac2f0979f0e91f0ac231dc3a3bc2e2bc130ac2b0bc171dc2b04c7704c2b05c2f0b79b20c4320c970fc7b20c6320c6710c6f2051d5460d8761d8ee15876158761d29e0d8763f8761d8ee15876152961d8760d8a61d8763f1460d11e1d8ee1d8ee1585e178263b82608ee6098860987e0987e098c60928e098ce218de0989244 = true := by decide +kernel
theorem c280 : R 280 7 0x18461185611856118d60b8460b846158463582e1182e1994e2f846358561182e1982e1182e158be1582e0b89e2189e4b87e3d8be3189e36a5e6c73305c5f0ec1b0cc1b0cc5f05c1b05c1b06c1b06c3306c3304c1307c1706c1f13c3306c3305c1706c3304c1b06c1b06c1310c130fc130fc130fc1318c1310c2736c1261425846118461184611846118461184609846098461184611846118d611846118461186619866098461184615846118360b866198260b84611846158460d82e198260b8461982609876118360d8a6218a61f8a61f8a61f8a6318fe36a566cb9305c1706c170bc5715c1f05c1708c1f05c1f05c3705c1707c1707c1705c3305ca707c1705c1f05c170bc4707c1706c3307c1706c1f06c1f05c370ac1f05c3707c2f05c1f05c1f05c1f05c1f07c4307c3f0fc7b1dc630799707c4307cd97262f8be298be298be2f83e2f83e2f83e279a6218be3586e0b3260f8be0f82cc783e0b3160f89e6987e2f8d6298a60f30e0f8b6393062f8d60f86e0f906278be1b8be8383e0f83e2783e5783e2196a6cc2b0ac770ac770ac7f0ac130ac130ac2b1dc2b0ac770ac2b08c770ac130996304c2b0ac770ac3b08c770e8ff0b8cf04c2b1dc2b1dc2b0a97f04c171dc2b04c171dc2b04c7704c770bc2de3c8310c830fc3f1ec8310c8319c431bc83125c98363f8361d8363f8563f854bf83613836098e62f8360d8fe0d8fe158560d8fe158fe158363f8262d8363f8262d8363f8560d8fe1583609834af8260d8fe1d27e0d84c658260d84e1584e12f162d8ce2d8862d87e1f8f62d8c6218de2d892ee = true := by decide +kernel
theorem c287 : R 287 8 0x308c2308c2308c2308c2308c2308c3308c1308c2308c2308c2308c2308c230cc330cc1308c2304c1708c2308c2306c3304c2311c2304c3b06c1b14c4314c3f14c6314c3f14c631fc6d4fc492c6158561986623856098262d82619866098261982619866118460985e118461b8261982619866098360d8661986609836218361f8361f8361f8363187631836218362484b0ac2b0ac2309c2b04c1316c130ac2304c1304c130ac230ac230bc2b06c1304c2304c3704c2b05c3304c4304c3f04c3f04c7b04c6304c6306c6f04c98f060b82e0982e098262d83e0b83e0b83e0b82e1186e0b82e0f82e0f82e0b83e0b82e0f89e0b8460b8d6098260f8360f8260f82e098460f86e0f8261583e2f8261583e0f82e0f82e0f82e0f8860f87e1f8f61b8c60f8de0f9b60f332d0c2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca713c231ac2b08c170cc1708c170ac5f0ac6b05c1713ca313c3f0fc7b17c6313c6d4ccd8eb60b82e09826098262d83e0b83e0b83e2782e1182e358260b83e0b82e0f82e0b83e0b82e1182e358260983e0d8360983e0b8261183e1b8262f8be0f83e0f89e0f82e0f8860f87e3987e1b8c60f8de0f9b60f32294c1705c1b05c770ac2b07c1707c1707c4f05c3305ca706c1705c7705c1f05c1707c4f05c3305ca71dc3b07c1706c1f06c1f13c1b0cc1f0dc2f05c1707c1707c1f13c1f05c1f10c1f0fc3f1ec8318c1f10c1f36c1e6355182e0b8260b826098b60f82e0f82e0f8be0b8460b8d61b82e0b83e0b83e0b82e098260f8360f82e0983e0b8261183e1b8261582e0f83e0f89e0f82e0f8860f92e398f61b8c60f8de0f9760f31262 = true := by decide +kernel
theorem c295 : R 295 7 0x61184611846118461184611846118361182611846118461184635846118461184619866198261184611856118460d82e198660982e1184611856118360b866098461988e098760d836298862987e2987e2987e298ce3f882a7892d0c1705c3705c770ac2b07c1705c2307c1707c1705c230dc1705c1f05c1f05c1708c171ac1f05c1707c5f05c2305c6b1dc3b07c1705c2307c1b07c1705c2307c171dc2b07c2f07c5f1dc5707c1707c1707c1707c1707c4307c3f0fc7b20c67079ab07c4307549956118462f846158463582e1182e118be118d6278460b846358be299ce158460b8460b8a60b8ae2f8560b82e2f8862f87e1f8f62f8ccd391e83881ccc2308c2308c230ac2308c2308c230cc230dc2308c2308c2308c230dc1316c3704c5b08c2308c2308c2306c1304c130dc1708c2b0bc1705c370bc370dc3710c370fc530fc3718c5318c371bc37124d98260982609826198261985e2b8ae1b8261b826098262d826198261985e0b8261b8262d826198261985e238362b8261b8261b82e09866178660b86e1786e2d86e1b8861b87e1f8f61b8c63b8c61b8861b8928ac2b0ac130ac130ac2b08c770ac2b0dc2b0dc2b04c1316c130ac2b08c370ac3704c5b049a304c230bc3b06c130dc5b04c3705c130ac2f05c170dc770dc370dc430dc970fc7b0dc6320c630dc6f0dcb93b61184611846118561184611846118661182611846118461185611846118d6118461986619826093461184611836198660982611856118560d82e198660982e0985623846098760d836298862987e298f62933e298ce3f8daa1892d0 = true := by decide +kernel
theorem c302 : R 302 8 0x308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac2b08c170cc3305c2308c230ac2b08c2305c170cc330ac2306c3304c230cc3304c130ac1705c1710c170fc170fc530fc5b19c171bc17265158661986619866198661984e0d3960b8660b86619866198661994e19866198361982e19866138ae198660b8660b94e198661388e0d866198361982e0d8260d84e0b8e60b82e2182e1f82e1f8fe3d8c63382e2182e4caa308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac230ac2308c2b08c170cc330ac2b08c2305c170cc330ac2306c3304c2305c3304c130ac1705c1710c1725c170fc531ec5b19c171bc172e5158260b8660b826098460b846098460b8260938e19866098660d866118261182e11826118260983e0d8660983e0d8261d8261d824e18360d8360d836218361f8361f8361f8363384e37832db834de9b308c2308c2308c2308c2308c1308c1308c2308c2308c226ec2308c2308c230cc330cc1308c2308c2306c330cc2308c2306c330cc1304c3a6dc1b06c5310c530fc5312c530fc5319c7f1b9b26b4c582e0b8660b866198660f82e0f82e1582e0b866198661982e0f82e0b83e0b82e1582e0b8661983e0d83e1b83e0b8660f8260b8560f83e0f856218561f8561f86e3385637852d983f4091308c2308c230ac231ac1708c1708c2b08c6b05c2305c3329c4f08c6b0ac2305c3305c2305c2b17c2b05c1713c4313c3f0fc7b17c6713c4155c48e661184615846158463582e1182e11856118d60b8460b8665389e118d6158460b8660b8460b8b62f8560b82e278862787e1f8f62f8ce27882a9891cc = true := by decide +kernel
theorem c310 : R 310 7 0x60b82e0982e098262d83e0b83e0b83e0b82e3982d2b86e094a60f82e0f82e0b83e0b8e60b49e0f82e0b8e60b496098260f8360936e0b83e1b83e0983e0f82e0f82e0f82e0f8860f87e1f87e1b8c60f8de0f8960f432a8c731ca471cc2b1fa4305c7305c730aa3e8ec171cc171ca3705c728c91a3ac168bc1670c170ac170ac17057ab10c430fc3f0fc3f18c6310c6d6fc48eb60f83e0d83e0d86e1b84e0f84e0f84e0f83e0b83d1584e0f97e2183e0b8360d44e0d83e1383e0f84e0f82e0f4461383e0f82e0f43e1383e5f87e0f82e0d8361784e0d3660f84abf8aabd84e0d84e0d84e0f8364183d0d84e1b83d0b8361b85e1783e1783e1783e1783e1783e1383e0f88384c1705a1305c8316a0f07c1707c1707c4282c4305c6b0da0680c1f05c1f059ff07c167e9f67cc1f139ef0fc171a9ea79c1e78c1e6f9afa09dc039db07c3707c830dc5e759d30dc4307c1de9c1f48c1f37c1f109cd4f6118461184611846118461184e1182611846118461184635856118461584619834e58261184615846158d611846138ae0cfa6158461188e23826118661984e098563f84e138b6318b61f8b61f8a63d8b631886378b64cacb08c2308c2308c230ac230ac2308c1708c1708c2b08c170cc330ac2b08c2305c170cc330ac2306c3304c230cc3304c130ac1705c1710c170fc170fc531ec5b19c171bc172644d8461185611856118d60b8460b846158460b866538561182e1938cdd8460b8b60b8560b82e278862787e1f8f62f8ce278dadd9319a = true := by decide +kernel
theorem c317 : R 317 8 0x305c1704c1704c1316c1f05c1f05c1708c1f05c1708c171ac37049c707c1707c1705c1304c1f06c1308c1707c3707c1704c2b07c1704c2b05a3307c1707c1707c1707c1707c4307c970fc3f0dc6707c6f075c7079f55461184611846158454d82e1182e1152e15844dd82e1182e18f76118460b8660b8b60b8552782e0b88621a162587e1f8c63388637444f86bb05c1704c1704c1316c1f05c1f05c1f05c1708c171ac3704a9307c1707c1705c1f05c2305a8f04c1307c1b04c2305c1f0dc1f04c1f13c130ac1692c1f07c1707c1707c1707c4307c970fc3f0dc6707c6f07c4b07a1d5461184615846158463582e1182e11856118d60b8460b8665382e118d6158460b8660b8460b8562f8560b82e278862792e1f87e2f8ce278dae1891ccc1304c12a2c1305c1305c130ac130ac3304c3307c1704c16a1c2304c2304c2b04c2b04c129bc230cc2304c3b04c2b07c3707c3b04a8304c1f13c3b04a5dedccf0bc1b10c1b0fc1b0fc1b19c1a9fc431bc1b12c1a7a5518260982609826118261182e098253d8460984609846098460f8260f8260982611826098261d82474f666788e0d8860d87e0d8c60d87e0d8c6218de0d8960d3c9fec1305a7706c3306c3305c1b06a7306c1b0cc1b0cc1b0cc1b0cc1304c1f0cc1b0ca6f06c1f0cc1b06a5b06a2f06c1b06c1b1cc1b09c4309c3f09c3f09c3f18c6709c4309c4b099e11d6158561d8563b85615846158d63b856158fe154d609856098563b875338ee15856118ee0b85639826134c609856158752f87611876158747585d2d8261d85e0b8ee158260b8ee158260b8ee158260b8ee1585e16f5e418864187e1f87e418c6418c6218de4189334 = true := by decide +kernel
theorem c325 : R 325 7 0x60b82e1b82e098262d83e0b83e0b86e0b82e0f82e0f82e0b83e0b82e0f89e0b8460b8d6098260f8360f82e0f86e0f8260f89e098560bb3e0f83e0b83e0b83e0b83e2183e1f87e3d86e3383e3783e2583e20a2b05c1704c1704c1316c1f05c1f05c3704aa707c1707c1705c1f05c2305a9707c4f05c2305c6b04c1307c1b04c2305c1f0dc1f04c1f13c130ac1695c1f07c1707c1707c1707ca307c3f0fc3f0dc6707c6f07c4b07a295461184611846158463582e1182e11856115460b8460b8665389e118d6158460b8660b8460b8562f8560b82e279462787e1f87e2f8ce278dae7891ccc1305c1304c1305c2304c2304c1307c1b07c2304c2304c1304c1306c1b06c2304c2304c1b13c2304c230cc230cc170ec128fc1b05c1b06c4306c3f06c3f06c3f06c6709c6f06c4b06a052760982609826098255583609836098360b8261154d518260984e0d4e60d8261138cdd8261982613836098461983609836098360b825334a51d84e12f7e1382e1390e218861f87e1f87e318ce218dae58951340294c1705c1b05c2f09a9f07c1707c1707c1705c3305ca706c1a9cc2705c1f05c33057bb07c1705c3305ca6a1a7b07c1706c1b0cc1707c3707c2f07c4f0ba6305a3707c1707c1707c1705da307c1707c4307c3f0fc3f18c6707c4307c4b079fd77611846118461184611846158461182e1182e11846158461182e1182e1986615856118460b82e118460b82e198660b89e0b846118461182e1982e0982e158e60b82e0b8860b8960b87e2987e2d8ce0b8de0b3f294 = true := by decide +kernel
theorem c332 : R 332 8 0x30cc330cc230cc230cc3311c46bbc1b0cc1b0cc3308c330cc3329c330cc3306c3306c330cc3311c2b0cc2306c3305c6b0cc3311c4706c3305c1b0cc3306c13068af0686306c7f10c7f25c7f0fc7f0fc6319c7f105eb2e56584e1588e235d623866238661584e235ce238361988e1988e23866238460984e2388e198ae198260d8660d5c667876218761f8761f8761f876338756f87620bc62482304c16b6c1b0cc1706c1ab5c1b06c3306c3306c3306c3304c130cc1b0cc1705c3306c3306ad306c1b06c1b62c1b09c4309c3f09c3f09c3f18c6709c4309c4b09acd0460b82e0982e098262d83e0b83e0b83e0b82e1186e095960f82e0f82e0b83e0b8460b8d60f89e0b8460b8d6098260f8360f8261183e0b8261183e1b83e0983e278261583e0f82e0f82e0f82e0f8860f87e1f87e1b8ce0f8de0f8960f58ae4c2b0ac4711c46b0c470cc470cc2b09c46afc4706c3311c3311c4708c2304c2711c4711c469bc1b0cc1aaeccf0ec430ec3f0ec3f0ec3f0ec670eab70ec4175c48ff61988e118462388e198661188e235662388e2384619846118661188e0d866198361988e11846118262388e2388e2313667876218761f876318761f8761f8763187620ba62489b05c1304c3708c1308c130dc1304aaf06c2304c230dc2b04c2b04c230cc1304c1f06c1f08c1308c3707c1708c1308c370ec1291c1b0dc1b06c4306c3f06c3f06c4306c6709c6f06c4b06a112c6098b6098262d826178261b8b60986e2d826118b63582609556098261b84d4f86e098462d5361b8be098462d8d6095160985d3b826118660d8261b8262d86e2f826158b53585e16f86179ae178ae1b8c61b87e1f87e1b8c6218de1b8961b41af8 = true := by decide +kernel
theorem c340 : R 340 8 0xc2b0ac4711c2b15c4715c4706c3311c4708c2311c230ac3308c2304c2711c470cc570cc1b0cc1ac7ccf0ec430ec3f0ec3f0ec3f0ec670ec430ec4181c48f5623866198660d8661984619846238661988e0d8660d8662388e1188e11846238462388e2388e2388d8588e118362390e2388e2388e15846118260d88e0d864650d61d8c61d8861d87e1d87e1d87e1d8c61d88301892a8c46c6c4711b1711c2311b1311c4711b0f11c4708c4721afebec4711af711c4711c46bcc3b11aef11aeb0ac6b11c22b6c5b117d311ac311c4721c329dc4711c470e8c630cce197c718c630fc3f0fc3f0fc3f18c6310c417fc496360b82d858660d82e0b8360b8360d8360d8660d866098260f82e0d83e0b8660d8660b82e0d8660d60e0d6060d8360d836138861387e1387e1387e318ce1388613896138821cc330cc330cc330cc330cc4711aff06c3306c3311c3306c330cc46b9c330cc1ab5c330cc4711c1b0cc1706c3306c13068bf06d8b06c7f10c7f0fc7f0fc7f0fc6319c7f105fb1246186619866198ae435f60b8660b8662b8660b8665357d5982e53865398660b8b60b1760bb460b89e2189e1f87e1f8c63389e20bee246930cc330cc230cc230cc3311c46bdc1b0cc1b0cc3308c330cc3329c470cc1b0cc330cc1b0cc3311c2b0cc2306acb0cc3311c4706c3305c1b0cc1b04c1a2dc1b62c1b1fc431fc3f1fc3f1fc3f18c671fc417cc494a6198661986619866198662388d79836198361986619866198665386619866198361983619866238ae198660d82e198662388e0d8660b836198360983459836c58363f8863f87e3f87e3f87e318ce3f882f789294 = true := by decide +kernel
theorem c348 : R 348 8 0xc1715c4711c230cc2305c1711c4711b430cc2311c2311c2311c2307c1715c5711c4708c230cc22387df33c3b0ec430ec3f0ec630ec3f0ec630ec430ec4189c48ff6098260982609826118261182e098259f8460984609846098460f826118261182609846098461d826158261d82474fb66788e0d8860d87e0d8c60d87e0d8c6218de0d9b60d67230c1705c1305c1304c5b07c1707c1705c1f05c1708c171ac3704b3707c1707c1705c1f05c2305b3307c4f05c2305c6b04c1307c1b07c1308c1f05c1308c1f0dc1f04c2b05c1f17c130ac1639c1f07c1707c1707c1707c4307c3f0fc3f0dc6307c6f07cdb07b2d9562b8ae2b88e2b85e2b8ae178662b846178ae238ae2b85e2b85e2b90e2b656178662b8462b8d63b8ae2b88e8d88e2390e1985e2385e1785e1985e158ee171be1785be785e6b85e158ee318ee1f87e3d8ee318ee378ee20c3624b1b0cc330cc3315c86cac170cc170cc330cca705c3305c3329d1ac9c170cc1715c1636c1768c1713c4313c6f0fc7b18c6713c4185c48d261184615846158463582e1182e11846118d60b8460b8665382e118d6158460b8660b8460b8462f8560b82e278862787e1f8f62f8ce278db09891ccc1715c4711c3308c1705c4711c4711b270cc2311c2311c1f06c1f05c5715c4711c470cc22347cb33c3b0ec430ec3f0ec630ec3f0ec630ec6f0ec4183c48f560b82e1b82e3b8561583e0b82e1183e0b83e0b82e1b82e0b83e0b83e0b82e1182e3583e0b82e0f82e0b8ee1d83e0b82e1183e0d83e0b82e0f82e1b8560f8360f8ee2b83e0b83e0b83e0b83e0f8860f87e1f8f6418ce0f6460f8de0f932e4 = true := by decide +kernel
theorem c356 : R 356 7 0x18461184611846118461984609846118461184611846118662369e098461188e1182611846118462388e098461984609875ab99bff8a6218a61f8a6318a61f8a62188637b56248c308c2308c2308c2308c2308c2311c2304c2308c2308c2308c2308c2308c3311b4b04c2308c4715c2308c1316c2308c2308c2b11c4704c230cc2304c3a41ccdfec5318c530fc5318c530fc5318c431b63f1251582e09826098460982e0b825a382609846098460f8260983e0b82e0983e0b846098460982609846098261d825a8fee0988e0d8860d87e0d8c60d87e0d8c6218de0d8960d88226c2308c2308c2308c2308c2308c2308c3308c1308c2308c2308c2308c2311c46acc1308c2311c1708c2304b3708c2308c230ac4711c1308c3308c130e8fb337f314c4314c3f14c6314c3f14c6310c6d8ec49456118462388e198362388e198461186611846238461188e118460988e1988e19866238662388e2388e2388e1d88e2382e198660b8660d836231ee67876218761f8761f876318761f8763187620c6e249db11c4711c3311c8711c4711b4f11b4b11c46d1c4711c3311c3311d1b11ab311c4733c45fac46d0c1729c470cb3f05c470cc4721c5711b2711a7b11c4711c3a408f333871f9c4310c3f0fc6318c3f0fc6318c4310633125658461184611846118461184611846118261182611846118461184611846118462388bf588e0b846118261182d9984611846118562388e09846118661d8261d1dc36fc6298862992e298c62987e298c6218db179729e = true := by decide +kernel
theorem c363 : R 363 8 0xc231ac2308c2315c2316c230ac22dfc2b08c6b0cc86dec5f08b7746ac2a2c230cc5717c2adccd603c5f19c5f0fc3f1ec5ed9c431b653123718461184611856118d60b8460b846158463582e1182e1994e27846358561182e1982e1182e158be1582e0b89e5189e1f87e3d8be3389e36c9e247330ac2b08c2308c2b08c2adfc230ac2b08c2b1ac3308c130ac230ac2f09abf04c2b0ac2308c2b11c4704c330ac3308c131dc3305c2f0cc1305c770ac2f0bc5310c530fc530fc5319c52d8c431bc83124ed8461185611856118d60b8460b84615846358561182e1994e2f846358561182e1982e1182e118be1582e0b89e2189e4b87e3d8be3389e36c962473315c5711c570bc5721c56dec2f15c570cc5729c2f15c2f15c4709abf0bc570bc1715c3315ca70bc2602c4721c5711d1b11a8709c2f0bc770bc2f05c2f0cc7713c2edbc2f35c2f1dc431dc3f0fc7b1dc671db5f1dc4191c495e615856118561185611855bb846158561185635826158261584615856118561182e15846158d61784c05846118562388e0984615866178263b8660b85e2d8260b8ee1585e178a6218a64b8a63d8a6338a5ad886379065cacb0ac2b1dc2b1dc2b0ac231dc2b1fc2adcc130ac130ac770ac2b1dc2b0ac230ac6b1dc2b04c26dbc130ac2b0ea5f0ac231dc3b1fd72aec12a0c2b1dc2b1dc2b0bc170bc5b04c2f04c4f1dc2f0b80720c4320c3f0fc7b20b6b20c6710c6f206417c62f8be298be298be738bdb38fe2f86e2f86e2f9a6218be358a62d6c6298be1b855af86e2d6b61b89e6987e2f8d6298a6738bed756d3f8b6398865386e2986e4186e2fa0ed30064189e2995e1b8861b96a80 = true := by decide +kernel
theorem c371 : R 371 7 0x60b82e1b826098262d8560b83e0b83e2782e118260b8560b89e0f82e27826098560d8360b8262782e118561b83e0983e278261583e0f83e278560b83e2183e1f8b61f86e3383e3783e2583e1e98b08c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac230ac2308c2b08c170cc3305c2308c2b0ac2308c1705c330cc1705c2308c2b08c1b0cc1305c230cc2304c2b05c1705c4305c3f05c3f14c3f16c6705c6f05c496861585611856118561584611856158661586e1584611846118461585611856358461586e198661b85615846118361986e118561182e158461b82e198661b82e15846198461b8ee1b86e1b8861b87e2987e1bcae298ce1b8de1b892d0c2b0ac230ac230ac2b08c230ac2b0dc2b0dc2b08c2b0ac230ac370cc3308c2306c330dc2b0ac2305c2b08c3705c330cc370ac4f0ac230cc130dc770dc370dc430dc9714c7b0dc3f14c670dc6f0dcb93b6118d611846118ae118b611856118d6158462b90c0d855bb8462b5de2d53611866158b6152a43b0262f8c62f92e1f8f62f8c6218db3d971b8c1705c3705c1304c5b07c1705c2313c3705c1707c1707c1705c1304c1f06c1f05c1707c1704c2307c3707c1307c5f04c2b05b8307c1f05c1f05c1f05c1f10c1f25c3f1ec3719c1f1bc1f2ec1f104d985615846158461585611846158561b8561b85611846118461586e19866118460d8661b856118561182e158461b82e198661b8560b51e15846198261b8ee1b86e1b8861b92e2987e1bd76298ce1b8de1b9728a = true := by decide +kernel
theorem c378 : R 378 7 0x6118461184611846118461184611866118261184611846118463584615846118461186619866098461184615846118360b866198260b84611846118360b8660984619846098760d836298862987e2987e2987e298ce3f8db4b892d0c1705c3705c770ac2b07c1705c2307c1707c1705c3705c1707c1707c1705c2305c6b07c1705c1f17c1705c770ec1f05c1708c1f06c1f05c1707c170dc2b07c3707c7715c1f05c1f05c1f05c1f07c4307c3f0fc7b20c6707ba307c6f07db17760d90e0d8460d90e0d90e238362b83613836238460d90e2b8560d846138b60d90e2b8ae0d90e2b8ae0d90e2b86e2b85615836438ae4388e2b90e2384e0d8ae2b856132ce13b8613856318561f8561f87e3d8563185620d1e24b1b15c570bc5715c8715c2f15c2f15c4715c570bc570bc1715c330bc5715c2f11b4f0bc5711c330bc5711c2f09c2f0bc770bc2f05c2f0cc7713c2ee7c2f35c2f1dc431dc3f0fc7b1dc671dc431dc41a2c494060d90e1994e0d866238660d90e2b82e0d8661382e0d8660d90e0d90e2b8ae0d90e2b90e2b8ae2b8364384dc78364388e0d90e2b83613836438ae4388e2b90e2384e0d8ae2b856132be130fe1385631856218561f87e3d8563185620d0e24bbb21b9b21b9721c5721b9321d1b21afb15c8735c8606c56deb4b15b2abca9e72c5715c2a569573587a05c6318c3f0fc3f1ec6318c43106831238582e0b86e0b85e1371e0f82e0b866278360b82e0f82e0f82e0b83e0b82e1982e5385da383e0b8360f82e0f82e0d8660f86e0f85e0f89e177160b70e0f82e0f82e0f82e0f82e0f8860f87e1f8f6318ce0f8860f8960f882b2 = true := by decide +kernel
theorem c385 : R 385 7 0x1846118461184615846118360b84611825d9846118461184611846118461184619846098461184611836198660984611846118361982611866118261d8360d8a61f8a6218a61f8a61f8a6338fe36d6e24a0308c6b08c2308c5708c5b08c2b1ac2315c86bec5b08c6b0ab7f08c56bdaab08c3308c5b0a96b3582317c6317c3f0fc3f17c6310c6dacc48dc60b82e1b826098262d83e0b82e1189e0982e0f82e0b83e0b82e0f82e0b8460b8d6098260f8360d82e0f82e098460f86e0f8260f89e098560b75e0f83e0b83e0b83e0b83e2183e1f87e1f86e3383e3783e2583e20a7b05c170dc1304c1316c1f05c1f05c1f05c1708c1305c1f05c1705c2305c6b04c1307c1b06c1708c1aa4c1708c1f0dc1f04c1f05c130ac1f07c1707c1707c1707c4307c3f0fc3f0dc6707c6f07c4b07ba9406118d61185611856118d60b8460b846158463582e1182e1994e27846358561182e1982e1182e158be1582e0b89e5189e1f87e3d8be3389e36d462475b08c2308c2308c2308c2308c2308c230cc2304c2308c2308c2308c6b08c2b08c2308c2308c330cc3304c2308c230ac2308c1b05c330cc1305c2308c230ac2306c3304c230cc2304c3b06c1b14c4314c3f14c3f14c3f14c671fc6da7c4972615856158261582615856118ee158561b8561b856098561582615856118563586e158be1b8262d86e278561582615856118ee1d86e0986e158561b82e3b8561b82e098b61b8261b89e3b86e1b8b61b8861b87e1f8f61b74e418ce1b8de1ad32f8 = true := by decide +kernel
theorem c392 : R 392 7 0x6118461184611846118561184611846198460984611846118461184635846118461184619866198261184611856118460d82e198660982e11846118460d82e198260b84619846098760d836298862987e2987e2987e298ce3f8db65892e4c2b0ac770ac770ac2b08c2b1ac770ac2b1fc2a5cc130ac130ac2b1dc2b0ac770ac2b08c7705c2b1cc1309b8b04c2b0ac3b46c3b08c770ac3ad4c2ec1c130ac1305c770ac1305c770ac1305c770ac1305c770ac2f0b82b20c4320c3f0fc7b20c6320c6310c6f20c499f60b82e1b82e098262d83e0b82e1b89e1b82e0b83e0b83e0b82e0f82e0b83e0b82e3982de58260983e0d83e0b83e0b825e383e1b83e0983e0f82e0f82e0f82e0f8860f87e1f8f61b8ce0f8de0f8960f88280c731cc2b1cc2b1f97305c7305c731ac2b1cbaf05c7305c72e1c171cb82f0bbf05b0305c7305c2b05c2b05c1609c4310c3f0fc3f1ec6319c431b6c7123c1846118461184611846158461184635846118460984609846118461184615846118463584611866198660984611846158460d866098461184615846118360b866198260b84611866118261d8360d8a6218a61f8a61f8a5dd8a6338fe36d8624be308c2308c2308c230ac230ac2308c1708c1708c2308c2308c231ac2b08c2305c2305c330cc1713c2308c2b0ac2308c1705c2308c1705c330cc2b08c1b0cc1708c2305c2b05c2b05c1705c4305c3f05e5714c7b16c6705c6f05cb96860b82e1b82e098262d83e0b83e0b83e0b82e1186e0b82e0f82e0f82e0b83e0b8460b8d60f89e0b8460b8d6098260f8360f82e1183e0b82e1183e1b83e0983e278261583e0f82e0f82e0f82e0f8860f87e1f87e1b8ce0f8de0f8960f76ae4 = true := by decide +kernel
theorem c399 : R 399 8 0x308c230ac230ac231ac170cc1708c2b08c6b05c2305c3329c1708c6b0ac2305c3305c2305c2b17c2b05c1713c4313c3f0fc7b17c6713c6db6c48e6611846118461184611856118461184619866098461184611846118d611846118461186619866098461184615846118360b866198260b84611846118360b866098460d846098760d836298862987e2987e2987e298ce3f8db6b892d0c1705c3705c770ac2b07c1705c2307c1707c1705c3705c1707c1707c1705c2305c6b07c1705c1f05c171dc3b07c1705c2307c1b07c1705c1f05c370ac1f0dc1f1dc5707c1707c1707c1707c1f10c1f0fc3f1ec8319c1ef3c1f1bc1f265c982e0b86e0b826098b60f82e0f82e1183e0b82e1186e0b82e0f82e0f82e0b83e0b82e0f89e0b8460b8d6098260f8360f82e0f82e098460f86e0f8260f89e098560f83e0b83e0b83e0b83e2183e1f87e3d86e3383e3783e2583e20b4304c5b04c1304c2f04c3704c4f04c1316c1304c3709b8f0dc1316c3717c1308c5b1ac1316c130bb0b0dc130dc5b04c230dc130dc1316c3717c130ac5a5cc2f0b82f0dc5b0bc570dc630dc3f0fc7b0dc6310c6f0dc4b0dc415e60b82e1b82e098262d83e0b82e1189e1b82e0b83e0b83e0b82e0f82e0b8260983e0d83e0b83e0b8261183e1b83e0983e278261582de583e0f82e0f82e0f82e0f8860f92e1f8f61b8ce0f8de0f8960f88280c2308c2b08c2b08c6b05c2305c230ac231ac1708c170cca705c231ac2b08c170cc1708c170ac170ac1705c4f10c4f25c3f1ec5f19c4f1b6cf1239982e0b86e098460982e0b8260b8260d8260984609846098260f8360f82e0f83e0983e0b8261d825e3836098360d8860d87e0d87e0d87e0d8ce138de0d8960d881fe = true := by decide +kernel
theorem c407 : R 407 7 0x1846118d615846158463582e1182e11856117fe0b8460b8665389e118d6158460b8660b8460b8562f8560b82e278862787e1f8f62f8ce278db7b891d6c2308c2308c2308c230ac2308c231ac2308c230cc2304c2308c2308c230ac2308c231ac2308c330cc3304c2308c2308c2306c330cc1305c2308c2b08c230cc170cc3304c1708c230cc2304c3b06c1b14c4314c3f14c7b14bfb14c671fc6dbcc498160b82e0982e098262d83e0b83e0b8460b83e0b82e1182e3586e0b82e0f82e0f82e0b83e0b82e0f89e0b8460b8d6098260f8360f82e0983e0b8261183e1b83e098be2f83e2f8261582cbf83e0f82e0f82e0f82e0f8860f87e1f8f61b8c60f8de0f9360f7eb20c2308c5708c5b08c2b08bf30ac230cc86fbc5f08c6b0ac6b08c56c6c5b08c330ac5f0a97b3583f17c6317c3f0fc7b17c6310c6dbac48d7611846118461184623846098461184611846158461184635846118662372e0984611846118461188e23626098b6118461185635846118661988df58262d84611866118261d2ec41076298c62987e298f6297ce298c6218db73892d0c5715c5711c5715c2315c2f15c2f15c570bc570bc5715c2f0cc5721c56f8c7715c570bc5711c2f15c470bc3311bdf0bc270bc2f0ac2f0cc2f0ac770b96f0bcd70bc2f16c2ef6c7718c770fc3f1ec7718c7710c77106e3125798262d8260982617826098462d826098b6098261b84dc986e098b61b8be098462d8d6098b60985d8786e2d8261b8b6098461b8261b826158b66986e2f826158b4b985e170661b8b6177ae1b8c61b87e1f8f61b8c6218de1b9361b7a2da = true := by decide +kernel
theorem c414 : R 414 7 0x60b82e1b82e098262d83e0b83e0b8460f82e0b8461b82e0b83e0b83e0b82e0f82e1182e0f89e0b8460b8d6098260f8360f82e0f82e0b8460f86e0f8260f89e098560f83e0b83e0b83e0b83e2183e1f87e3d86e3383e3783e2583e06b6b08c230ac230ac231ac1708c1708c2b08c6b0ac2305c3329c1708c6b0ac2305c32abc2305c2b05c2b05c1713c4313c970fc7b17c6713c6dc0c48e661184611846118461584611856118460b8460b84611846118461184635856118460b8460b8661982e11846118461184615856118460b82e19866158460b866098461182e158261582e0b82e2182e1f82e058a63d8b63382e3782e4cb6b05c1704c1704c1316c1f05c1f05c2305c1f05c1708c171ac3704bb307c1707c1705c1f05c2305c6b07c4f05c2305c6b04c1307c1b07c1308c1f05c1308c1f0dc1f17c1307c4f04c2b05c0707c1f05c1f05c1f05c1f10c1f0fc3f0fc3719c1f1bc1f12c1f0065584611846118460d8460984611846118461184611846198661982611846118460d866098461184611866198261184619846098760d8362987e2987e2987e29886298ce3f8df278923ac2308c2308c2308c230ac2308c2308c3308c1308c2308c2308c2308c2308c230cc330cc1308c2308c2b08c2306c1708c2304c1708c2308c4f08c1b0cc1308c3308c130ec1b06c5310c530fc530fc530fc5319c7f1b6fb12579856158ee158ee15856118ee158fe1582615826158563b856158ee15856118ee158261373e09856158ee15856118ee1d6ae1763e098563b8563b8561782e3b856098ee0989e3b85e17086418864187e1f8f641ca6418ce218de41b8ada = true := by decide +kernel
theorem c421 : R 421 2 0x308c2308c2308c2308c2308c2308c2308c3308c1308c2308c2308c231ac230ac2308c1b05c330cc1305c2308c2308c2308c2308c230cc330cc1308c2308c2306c3304c230cc2304c3b06c1b14c4314c3f14c3f14c3f14c671fc6dc2c49726158561184611846158561184615856198461b85611846158561185615846158d611856198661986e15856118460d8660985611856158461982e198661b82e1584619846098ee1b86e1b8861b87e298f61bcae298ce1b8de1b892d0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c14))) (appendSafe (appendSafe (cs c22) (cs c30)) (appendSafe (cs c37) (cs c43)))) (appendSafe (appendSafe (appendSafe (cs c48) (cs c54)) (appendSafe (cs c61) (cs c67))) (appendSafe (appendSafe (cs c75) (cs c82)) (appendSafe (cs c89) (cs c96))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c102) (cs c109)) (appendSafe (cs c117) (cs c123))) (appendSafe (appendSafe (cs c130) (cs c137)) (appendSafe (cs c145) (cs c152)))) (appendSafe (appendSafe (appendSafe (cs c160) (cs c168)) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c191) (cs c196)) (appendSafe (cs c201) (cs c206)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c211) (appendSafe (cs c216) (cs c221))) (appendSafe (appendSafe (cs c226) (cs c231)) (appendSafe (cs c236) (cs c243)))) (appendSafe (appendSafe (appendSafe (cs c251) (cs c258)) (appendSafe (cs c266) (cs c273))) (appendSafe (appendSafe (cs c280) (cs c287)) (appendSafe (cs c295) (cs c302))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c310) (cs c317)) (appendSafe (cs c325) (cs c332))) (appendSafe (appendSafe (cs c340) (cs c348)) (appendSafe (cs c356) (cs c363)))) (appendSafe (appendSafe (appendSafe (cs c371) (cs c378)) (appendSafe (cs c385) (cs c392))) (appendSafe (appendSafe (cs c399) (cs c407)) (appendSafe (cs c414) (cs c421)))))))
end Cpd2
namespace Cpd1
def R := chunk book pd1 pd2 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd1 i n := chunkSafe Cpd2.safe ok
theorem c0 : R 0 8 0xc3713c4f0ac4f0ac4f13c1f13c4f07c4f14c530ac7f07c1707c4f0ac3707c830dc532bc1f07c1f0ac1f07cc81c06c19cd016cc81203407c4c0039986e278a62f8be1589e0f89e0f89e298a6158fe0f82e0f89e358561b83e4183e1b83e0f83e1595e0f8565b990380d0319a02b990220600d8980073304c1304c2304c2304c1314c2b04c1b04c1313c1308c1308c1308c531ac2b04c2b06c7f04c1314c1313c5b13c1308c1308c1314c2b0ac1b1fc1b15c130cc2b04c1304c1317c1308c2709c1313c2b21c1305c1b05c581bc581ac7014c581002c056058461184611ab6158462b8462f846158461584635866118d62f8be1185611866198a6298ae2b8be158562b8b8338b831948279681e050080b80073308c2317c2313c2305c2305d0714c5f08c6b13c231ac1708c6b17c230ac2305c231cc5315c5717c5f05c4f1705b170541404f2d0380900f17000e66118462f846158463582e118be118be118d6278460b846358be2f8a6158460b846398a60b8ae2f8be0b82e2e0962e0882007e2e0701001626001ccc1705c3705c1304c5b07c1707c1705c2307c1705c230dc1705c1f05c1f05c1707c1705c2305c6b07c4f07c4f05c2304c1307c1b07c1705c2307c1705c2307c3707c1704c2b0dc5f0dc2b07c1707c1707c1707c1707037070300b02b0d027070218161184615846158463582e1182e11856118d60b8460b8665389e27846158460b8660b8460b8562f8560b82e2603e260300a0262e01e2601002001cc = true := by decide +kernel
theorem c8 : R 8 8 0xc5314c531ac531ac53142270ac5088c5316c4f14c6b14c6b14c688721b0ac530ac7c85c5b1421316c4c8320b14c6b14d5b142070acaf1f2007f1fb141f70ac531c1f31cc5f141ef9d1eb16c4f0a1e7161e0771d875ca30fc3c60c930fc6c2bc49816358d6adab0e98d63439e358be3595e358d634396538d0e38b8e18d635ab65237e723771036e2e360d63563d8f63d8f6599263d8de598961f881ccc5f17c5317c5317c5f39c5c69c3717c3717c3717cd068c5f1ac5317c5f14c5f17c6b0dc2867c3717c5f0dc4f17c6b14c5f1419b1d1970dc5b1c19317c6b0dc4f14c5f0dd072018f6918b0dc4f14caf0d1870dcb734c6334d2460cb318c602acd9816358d62f8d6278d0bf8d6822f6738be342ee278d0b996e342de2f8d6562d0b22c0af9cf102b62f8b8ab89e338ce338ce49926338ce4992631881ccc4f13c3713c770a1530ac4f13c6b07c4f07c4f13c6b0dc4f13c2b13c2b13c4f39c4c53c1f13c4f07c4f3214b13ca71d1470ac4f1f14307c171613f13ca70ac4f0dcaf0713b07c5f0dcaf07dbb071370713307d6f32c4332c3f0fc7b18c6429c8d816358d62f8d6578d096256358be358be3424e278d65b8d0918b88f9ce562308a220879ce5a2162f8b883a46378de378de378de318ce5595621881ccc1705c3705c831610307c17070ff05c6b070fb05c6b0dc143dc1f05c1f050f307cb705c683b0eb07c4c390e305c6b200df070db070d7050d3070cf050cb07c3707cb7200c70dc5f0d0c307d6f070bf07d23070b82dca02cc942bcb02ac9029ca9816358d6578d6578d05196e3413e3595e34136578d65b9484b898498d65611e6e110421065b95e2e0fe900f62589625896258966d926479503b881cc = true := by decide +kernel
theorem c16 : R 16 7 0x611846118461184615846158461182e1182e11846118461184635856118460b8460b8661982e1184615856118460b82e19866158460d866098460b866098261582e0b829338291f829598a0fb8b0b18288982868a7b0ac2b1dc2b1dc2b0ac231dc2b1fc28abc130ac130ac770ac2b1dc2b0ac231dc2b04c24aac130ac2b0e2a70ac231dc38a8c2ca7c130ac2f05c770ac131dc1313c5f0bc2ca3c8098c808d1f06fc80a6c806313842c803156582e0b86e0b85e1252e0f82e0b8460f82e0f82e0b86e0b82e0f82e0f82e0b8660b94e0f82e0b83e0b82e165260f82e0b8660f82e0d83e0b82e0f82e1b8560f86e0f8594783e0b82e0e4b60e460f4368c42b60e5160e26e0e17ac6c4f13c4f13c3738c4f13c533cc5f17c2b38c4f13c1ca1c4f13c3713c4f0ac4f0ac4f13c1f13c4f07c4f13c6b14c530ac7f07c1707c4f13c6b0ac3707c830dc5f14caf07c1f07c4f0acaf07c4f0728332c9475c7b34c6732c6c2dc496d6718993f9e6279c6264f6658993b996279e139b09364d133996279c6799a1319a6784bf524b6659e6644ae5192e518f6318ce218de5189621881ccc4f13c4f13c3713c5317c5f0ac4f07c4f07c4f13c6b0dce313c4f0acf313c4f0ace313c4f07ccb13c4f14c530ac7f07c1707c4f13c6b0ac3707c8307c4f0dcaf07c1f07c4f0acaf07c4f0acb732ca30fc7b34c6732c6c2cc496367189e798b9299c62649e27996279e125b09224811f99626476719e66846e659c712466659e117996704564b92e1f8f6938ce1f8de4b8961f881cc = true := by decide +kernel
theorem c23 : R 23 8 0x308c6b08c2308c5708c5b08c2b08c6b0ac230cc84b7c5f08c6b0ac6b08c54b2c5b08c330ac5f0a2af35297172ef17250891d3171a45412c400a0e660b82e1b82e098262d83e0b82e1189e1b82e0b83e0b83e0b82e0f82e0b83e2782e1182e358260983e0d83e0b83e0b8261183e1b83e0983e27826158297583e0f82e0f82e0f82e0e50e0e4991039e1a2fe0e2560e1fe0e5cabcc2308c2b08c2b08c6b05c2305c230ac2305c3329c1708c6b0ac2305c30b0c2305c2305c2b05c171327f132e08721b17177131243d098d7619866198662b9096f82e1982e198661994e0b8660b866538a96982e538660b8660b8b60a5560bb460b8993d8996c428e4338b9898a61e04a70b08c230ac230ac231ac1708c1708c2b08c6b05c2305c3329c2b08c170cc14afc2305c2b05c2b05c1713277132d4841c71716f131203b0e8dc611846118461184611846118461184619846098461184611846118461184611866225a6098461188e0b846118260b84611846118562388e09846198460987151999498a1398a1258a1678a1038a0cc2888c1b846a7b0cc330cc230cc230cc3311c44b2c1b0cc1b0cc3308c330cc3329c330cc3306c3306c330cc1b0cc3311c2b0cc2306c170cc3311c4706c3305c1b0cc1b04c18a7c1b62c1b1f26f1f2471f2c71f2006516b1f140360895460b82e0982e098262d83e0b83e0b83e0b82e1182e3586e085860f82e0f82e0b83e0b8460a57e0f89e0b8460b8d6098260f836098460b83e1b83e0983e27826158295d83e0f82e0f82e0f82e0e4d60e480fe3f61a2ce0e22e0e1ae0e56ae4 = true := by decide +kernel
theorem c31 : R 31 7 0x60b82e1982e198665b83e0b83e5b82e3596a5f83e0b8660b96e1982e0f82e6f83e5b82e3596a5d8560b96e198660f90e0f96e1896e0f866a195e5b83e4183e0f8562783e2e962579c6219c61f87e3d9c633b0e219c62063e24b1b0ac2b08c2b08caf0ac6b08c2b2bc330ac370ac23084ab08caf0ac6b08c2b0cc5929c370a4a30849f0849b08c23504970d4930d48f08caf50caf2dc371dc370dcf310cf30fc3f1ecf318cf318c431b31b125158be2f8a62f8a62f8be0f8be0f8be0f89e2f8d62e9161b82a4383e2f83e0a9060f82a3f83e278be358ba3d8a62983a3b83e2d83e278a23983e1b906278be0f83e0f89e0e8de698866987e1f8f6698c6218d98b9b6688d2b2c2b0ac770ac7519c2b1ac770a4611745b20c2b20c2b1dc2915c772bc2b1ac770ac811444f20c291244510c2b1ac750f4390d43320c290bd6f1dcaf20c7720c4f17408f03bf10c430fc3f0fc7b18c6318c6710c6cc4c495960b82e1b82ed68521383e0b83e0b83e9182e3586e0ba460f82e0f82f35a421183e0a83e0f89e0b8d690836d682e0fc5a0983e0b83e91c5a0783e1b83a0583e27b5a0383edc776218861f87e1f8f6318ce218d98189621882bcc1705c3705400ff3fb07caf05c6b07c17073f705c37053f307c1707caf05ca4fb3eb07c14f9c1f053e0f73db073d7053d3073ccf2c1cf1c1707caf0dcaf07c37073c0efc1f6e3bb10c430fc3f0fc7b18c64ed3b310c40bfc9963759d4749d0739cc729c8719c5891c39b1c1881bf879bc6e9b86d9b46c9b06b9ad891ab971a9971a7879a5879a3881a06799c669998919793194649918818e6318b9b1898918661183881818917f9317d8817a5e29c = true := by decide +kernel
theorem c38 : R 38 7 0x6358d6578d6578d2eb9be34ba634b9e349b6578d66f949f4b6ac99baa6a228699e5a9423e8920e7c6218868592e1f8f6318ce218d9a9971b8c2b0ac230ac230ac6b2b5cb08caf0ac6b2b5c70cc2b20c2b08c2970c230ac232bc2b1acad6fc33155bb14c296dc231ac6b8c53d40c2b0cc2314c770ccb750cb714c4f1d5b36b3df3cc433cc3f0fc7b3cc673c5af10c6cd0c4963611846118d6118d61184610b5610b4e19842d1846118d6118d611842cf84611862ccb2e29842c8b1e6f8424cb12c384635846358d2baa727f846198462887a1c829ed8862187e1f8c63187e1f8c6318863667e24a7b05c170dc1750c5560c1f05c1f2dc171ac1f05c8705cdf07c1707c1729cdd5fc1f2dc171acdd5ec2b05cdf8c57721ca729c1f21c1f50c1f2dd432bc1d0dc1f073cf07d230757361c4361c3f0fc7b18c6761c6f61c40cec495e619866198d6198d619862b6ad2b390e18ac6198663586652abaad86618aae4386643862a98fe18a9aa595e18932a2a86187a29ea764394e529f61990a4a8ea19c5a08796218861f87e1f87e1f87e318ce218819b892a8c170553705c831653307c1707c170752f05c694a5270d52147c1f05c1f0551b07c154551143c1f13c171a509415013fc1d3e4c9314c307c3707c8307c4f204f53c4ef07c1cf1c1f48c1f37c4310c3f0fc3f0fc6319c431b333124e9395c984611846358463585611856109c60b8460b846118d6118d26e9b6158426b82e1182e189a60b84267856578463582e6f861e98561190e1899262986189262d8560b82e218861f87e1f87e1f8f6318ce218d9979329e = true := by decide +kernel
theorem c45 : R 45 8 0xc6b1acad87caf1a61b2dca585c6b2bc6b37ca5566131a4d97059f37555474d72d4a921457483f310c430fc3f0fc3f18c6710c6cdcc48d760b95e0b8460b8461595e1195e0b8d656c1e1982e0f82e11856578562789e1982e6f8560b95e118461195e10c160f90e0f82e198460f8ee1996e1b96e1589e1ac0e0f83e798867987e1f8f6798ce7987ec38d9b7892a8c231ac231ac2308c2b08c2b08c6b05c2305c230acaf08c6b05cb708c6b17c5f08c6b0ac231ac2b13c4f05c3329c5f08c6b0ac2305c3305c2305c2b17c2b05c1713c4313c6313c3f0fc7b17c6313c6cdac494560b82e1982e198665b83e0b83e5b82e3583e0b8660b9be1982e0b94e6f8560b9be198660f90e0f96e18c060f82e0f8660f96e1995e0f9060f83e1589e0ebfe718867187e1f8f6718cec38de71881b389280c331ac331ac3329c3329c330cc57215fb05c3305c330ce230cca705caf0cc6b05d230cca70ccb70cca705cdf0cca705ca737c4f13c3329c5566c1729c3305c3305c5b0545305e6b05c4f10c4f0fc4f0fc3f1ec6319c4f10363125a194e5396e52beaf8bde6f94af594f1194aad9be53a46527d2dcb2e6eafaa8a32699ba5290227a42107ce218861f87e1f8f6318ce21881af891c2c4f13c3713c5317c5f0ac4f07c4f07c4f13c6b0dc1579c2b17c2b13c4f05c4f13c5314c2b1fc1f05c1f13c1578c2b0dc1f20c1f13c532bc1f07c1f13c2b37ccb10ccb0fc3f1ecd319ccb1b35b12ccb0f5018463584635846358463585611856118d60b8460b84614bbe118d60b95e118d60b9be1994e14bb6118d60b95e118d60b9be1994e0b89e278561182e1982a8b8460b8560b8560b82e2788627d0e2787e1f8f62f8ce278d9ab972c6 = true := by decide +kernel
theorem c53 : R 53 7 0x18d3358d3338d3318d32f8d6578d30d95e3596afcbde2f8d2eb95ae4b4ac0aca989c65b95e2e8ba2c849fd8c63187e1f87e3d8c6318863672e2473305c170cc170cc332dc171aca707c170cc172dc3305c1f05cdf07cb705c6b2d65b0ac1737c330cc1f21c1f2dc3195c1f05c1f0cc1f2dc332bc1f20c1f07c1f48c1d94ce310ce30fc3f1ece319d871bce3103931253d84635846358465b84635856578463582b27846358461184611856118d60b8d65382e118561194e0b8460b8665389e118d6158460b8660b8460b8562f8560b82e27886278862787e1f8f62f8ce27881c78928ac1705c3705c831664b07c1705c6b13c370561707c1707c157ac1f055d307c4f05c6991643205a30756307c170752d8f63b07c3707c8307c4f206358c62f07c1cfdc1f48c1f37c4310c3f0fc3f1ec6319c431b38b12c431057984635846358431584635856578463582e6f8463584611856118d6158463582e1182e3589e158463582e1182e1994e27846358561182e1982e1182e158be1582e0b89ee789e2189e1f87e3d8be3389e3670e6ca530ac2b08c2b08caf0ac6b08c2b2bc330ac370ac231acaf08c2b0cc332dc370a5db08c2321c330dc2b08caf0ac6b0ccb70cca70dc4f0a6270cc230dc770dc3738c4338c3f0fc7b38c3f3cc6738c6cdec49406118d6118d6118d6118d615846158463582e1182e11856578463582e6f8665382b11846358463595e1595e118d60b9be1994e0abce118d6158460b862918460b8460b8560b82e278862787e2787e1f87e2f8ce278d9bb892bc = true := by decide +kernel
theorem c60 : R 60 6 0xc231ac6b0ac230ac231ac1708c1708c2b08c6b05caf08c170cca713c231ac2b2bc21a6c172bc231ac172dc3329c4f13c231ac2b08c170cc1708c170ac5f0ac1705c4f10c4f0fc4f10c3f1ec5f19c4f1b3af125298534b84635856578463582e5b8463582b4984635846358d615846158463582e1182e11856118d60b8460b8665389e118d6158460b8660b8460b8562f8560b82e27d0e278862787e1f8f62f8ce278d9d58928ac2b0ac231a68308c2b2bc3308c370ac230acaf08caf0ac6b2b68f08c2b0cc332dc370acaf08c230dc314dc2b08caf0ac6b0ccb70cca70d52f0a68b0cc2314c770dc3738c4338c3f0fc7b38c433cc6738c6ce9c494f6118d6118d61595e118d60b9be118d60ad0e118d611846118d341856118d60b8460b8463585610c3e0b8460b8665389e118d6158460b8660b8460b8562f8560b82e2787e278862787e1f87e2f8ce278d9d189294c2b0ac230ac2b1acaf0cc2b20c2b08c2b2bc230ac232bc2b1ac33155f714c2b2bc23085ab08caf0867f5056f20c2b0cc2314c770ccb708caf14c4f1d67b6b4033cc433cc3f0fc7b3cc673cc4310c6ce7c49456118d634cee118d610ce6118d62b9be118d62ccde118d6118d6118d61595e118d6158d6578665b846358b32584635856118d6158461990af98be118d6158d6118aab58b611866158be148c2147fe2f8c62f8862f87e1f8f62f8c6218d9cd892f8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c23))) (appendSafe (appendSafe (cs c31) (cs c38)) (appendSafe (cs c45) (appendSafe (cs c53) (cs c60)))))
end Cpd1
namespace Cpd0
def R := chunk book pd0 pd1 0
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN pd0 i n := chunkSafe Cpd1.safe ok
theorem c0 : R 0 3 0x208801f87c1e8781d8741c8701b86c1a86819864188601785c1685815854148501384c1284811844108418862187e1f87e3d8c633886360fe247271ac6b2bc6b2bc681ecb71a0771acaf1a0732bc6b2dca41bc4f1a06b2b067370601705b2dcaf170574805013048110400f0380d0300b02809020e661184615846158463582e1182e11856118d60b8460b8665389e118d6158460b8660b8460b8562f8560b82e2603e260300a0262e01e2601002001cc = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, pd0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cpd0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cpd0.safe 0 _ (by decide +kernel)
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cpd0.safe 1 _ (by decide +kernel)
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cpd0.safe 2 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [10, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677883427282207 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127195__k13

open PEqualNP.Outside.V_meta_127195__k13 in
theorem PEqualNP.Outside.V_meta_127195__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677883427282207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15564677883427282207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  · by_cases h9 : b ≤ 9
    · apply ExactFront.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    · apply ExactFront.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
