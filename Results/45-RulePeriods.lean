/-
A problem in cellular automata

Which periods are possible in reversible Rule 115?

Start with two bi-infinite rows of bits, each containing finitely many 1s.

To generate the next row, copy the older row and flip the bits wherever the newer row has a 0 or the middle 1 of a 110.

Repeat with the two most recent rows.

Formenti and Kamilya proved that every such initial configuration is periodic.

We prove that the possible least periods up to 120 are exactly

3, 6, 12, 15, 27, 30, 54, 60, 63 and 108.

Moreover, every one of these periods can be realised with both initial rows supported on the same seven consecutive sites.

Seven is best possible. Six sites cannot realise period 108.

Definition of the rule
https://arxiv.org/html/2606.13159v1#S2.E1

Periods and original questions
https://arxiv.org/html/2606.13159v1#S3

---

The sites form the whole integer line. At each step the current row becomes
the past row. At each site, flip the old past bit if the current bit is zero
or the current three-bit neighbourhood reads 110. This gives the new row.
The two starting rows share one interval in the seven-site assertion.
There is no spatial boundary or size restriction in the classification.

Formenti and Kamilya, The Curious Case of Reversible Elementary Second
Order Cellular Automaton 115, equation (1), Table 1 and section 3.
The authors prove periodicity for finite seeds and give several examples
and a construction using least common multiples.
https://arxiv.org/html/2606.13159v1#S2.T1
https://arxiv.org/html/2606.13159v1#S2.SS1.p5

Earlier work includes Korea Superintelligence Labs on short periods,
the finite period-nine exclusion in trureturing, and the Lean4Human
counterexample at 54 to the question about twin periods.
https://lean.up.railway.app/papers/caperiods-v1.pdf
https://www.trureturing.org/research/formenti-kamilya-2026-resoca-115-question-1/
https://github.com/lean4human/L4H-20261207-135219-8178-RESOCA115EveryPeriodHasATwin/pull/3

Ma and Zhang classify least periods through 36 for finite seeds and
through 24 for arbitrary states.
https://doi.org/10.5281/zenodo.25417649

For arbitrary starting rows, the same list classifies least periods
divisible by three through 120. For finite seeds, all return times
are divisible by three.

CaDiCaL supplies resolution hints for the exclusions. Lean's kernel checks
the resolution steps, the ten examples and a simultaneous calculation for
all 4096 pairs of six-bit starting rows.

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Int.Basic
public meta import Lean.Elab.Tactic
public meta import Lean.Meta.Tactic
public meta import Mathlib.Algebra.Group.Nat.Defs
import Lean.Elab.Tactic.Omega

public meta import Std.Tactic.BVDecide.LRAT.Parser

@[expose] public section
namespace RulePeriods

def rule (past left center right : Bool) : Bool :=
  past ^^ ((!center) || (left && (!right)))

def Trajectory (x : ℤ → ℤ → Bool) : Prop :=
  ∀ i t, x i (t+1) = rule (x i (t-1)) (x (i-1) t) (x i t) (x (i+1) t)

def Returns (x : ℤ → ℤ → Bool) (p : ℕ) : Prop := ∀ i t, x i (t+p) = x i t

def FiniteSeed (x : ℤ → ℤ → Bool) : Prop :=
  ∃ b : ℤ, ∀ i, (i < -b ∨ b < i) → x i (-1) = false ∧ x i 0 = false

def Least (x : ℤ → ℤ → Bool) (p : ℕ) : Prop :=
  Returns x p ∧ ∀ d, 0 < d → d < p → ¬ Returns x d

/-- Each entry gives the period, past mask and current mask, respectively. -/
def seeds : List (ℕ × ℕ × ℕ) :=
  [(3,0,0), (6,3,0), (12,6,1), (15,1,0), (27,2,1),
   (30,11,0), (54,50,1), (60,22,1), (63,5,0), (108,110,5)]

def periods := seeds.map Prod.fst

def layer (m : ℕ) (i : ℤ) : Bool :=
  if 0 ≤ i ∧ i < 7 then m.testBit i.toNat else false

def Realizes (p a b : ℕ) : Prop :=
  ∃ x, Trajectory x ∧ FiniteSeed x ∧ Least x p ∧
    ∀ i, x i (-1) = layer a i ∧ x i 0 = layer b i

def SeedClaim : Prop := ∀ c ∈ seeds, Realizes c.1 c.2.1 c.2.2

/-- Both starting rows vanish outside a common interval of length n. -/
def Fits (x : ℤ → ℤ → Bool) (n : ℕ) : Prop :=
  ∃ a : ℤ, ∀ i, (i < a ∨ a + n ≤ i) → x i (-1) = false ∧ x i 0 = false

def Classification : Prop := ∀ p : ℕ, 1 ≤ p → p ≤ 120 →
  ((∃ x, Trajectory x ∧ FiniteSeed x ∧ Least x p) ↔ p ∈ periods)

def Unrestricted : Prop := ∀ p : ℕ, 1 ≤ p → p ≤ 120 → 3 ∣ p →
  ((∃ x, Trajectory x ∧ Least x p) ↔ p ∈ periods)

def Width : Prop :=
  (∀ p ∈ periods, ∃ x, Trajectory x ∧ Fits x 7 ∧ Least x p) ∧
  ∀ x, Trajectory x → Fits x 6 → ¬ Least x 108

end RulePeriods
end

/-! ## Proofs -/

@[expose] public section
namespace RulePeriods

/-- A mask records the permitted literals. A bit at 2i+b denotes v(i)=b. -/
def Sat (v : ℕ → Bool) (mask : ℕ) :=
  ∃ i, mask.testBit (2*i + (v i).toNat) = true

def lit (i : ℕ) (b : Bool) : ℕ := 2^(2*i+b.toNat)

theorem unit {v : ℕ → Bool} {i : ℕ} {b : Bool} (h : v i = b) :
    Sat v (lit i b) := ⟨i, by simp [lit,h]⟩

theorem left {v : ℕ → Bool} {a b : ℕ} (h : Sat v a) : Sat v (a ||| b) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, by simp [hi]⟩

theorem right {v : ℕ → Bool} {a b : ℕ} (h : Sat v b) : Sat v (a ||| b) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i, by simp [hi]⟩

theorem resolve (v : ℕ → Bool) (a b i : ℕ) (u : Sat v a) (w : Sat v b) :
    Sat v ((a ^^^ 2^(2*i)) ||| (b ^^^ 2^(2*i+1))) := by
  obtain ⟨j,hj⟩ := u
  obtain ⟨k,hk⟩ := w
  by_cases h : 2*j + (v j).toNat = 2*i
  · have e : j = i := by cases hv : v j <;> simp [hv] at h <;> omega
    have ne : 2*i+1 ≠ 2*k+(v k).toNat := by
      intro eq
      have f : k = i := by cases hv : v k <;> simp [hv] at eq <;> omega
      subst j; subst k; omega
    exact right ⟨k, by rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne ne, hk]; rfl⟩
  · exact left ⟨j, by rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (Ne.symm h), hj]; rfl⟩

theorem impossible (v : ℕ → Bool) (h : Sat v 0) : False := by
  obtain ⟨i, hi⟩ := h
  simp at hi

def cell (p i t : ℕ) := i*p + t%p

def Grid (p : ℕ) (v : ℕ → Bool) :=
  ∀ i t, v (cell p (i+1) (t+1)) =
    rule (v (cell p (i+1) (t+p-1))) (v (cell p i t))
      (v (cell p (i+1) t)) (v (cell p (i+2) t))

theorem base0 (p : ℕ) (v : ℕ → Bool) (g : Grid p v) (i t : ℕ) (s : Bool) :
    Sat v (lit (cell p (i+1) (t+p-1)) s ||| (lit (cell p (i+1) t) true ||| (lit (cell p (i+1) (t+1)) s))) := by
  by_cases h0 : v (cell p (i+1) (t+p-1)) = s
  · exact left (unit h0)
  apply right
  by_cases h2 : v (cell p (i+1) t) = true
  · exact left (unit h2)
  apply right
  apply unit
  rw [g]
  cases s <;> cases e0 : v (cell p (i+1) (t+p-1)) <;> cases e1 : v (cell p i t) <;> cases e2 : v (cell p (i+1) t) <;> cases e3 : v (cell p (i+2) t) <;> simp_all [rule]

theorem base1 (p : ℕ) (v : ℕ → Bool) (g : Grid p v) (i t : ℕ) (s : Bool) :
    Sat v (lit (cell p (i+1) (t+p-1)) s ||| (lit (cell p (i+1) t) false ||| (lit (cell p i t) true ||| (lit (cell p (i+1) (t+1)) (!s))))) := by
  by_cases h0 : v (cell p (i+1) (t+p-1)) = s
  · exact left (unit h0)
  apply right
  by_cases h2 : v (cell p (i+1) t) = false
  · exact left (unit h2)
  apply right
  by_cases h1 : v (cell p i t) = true
  · exact left (unit h1)
  apply right
  apply unit
  rw [g]
  cases s <;> cases e0 : v (cell p (i+1) (t+p-1)) <;> cases e1 : v (cell p i t) <;> cases e2 : v (cell p (i+1) t) <;> cases e3 : v (cell p (i+2) t) <;> simp_all [rule]

theorem base2 (p : ℕ) (v : ℕ → Bool) (g : Grid p v) (i t : ℕ) (s : Bool) :
    Sat v (lit (cell p (i+1) (t+p-1)) s ||| (lit (cell p (i+1) t) false ||| (lit (cell p (i+2) t) false ||| (lit (cell p (i+1) (t+1)) (!s))))) := by
  by_cases h0 : v (cell p (i+1) (t+p-1)) = s
  · exact left (unit h0)
  apply right
  by_cases h2 : v (cell p (i+1) t) = false
  · exact left (unit h2)
  apply right
  by_cases h3 : v (cell p (i+2) t) = false
  · exact left (unit h3)
  apply right
  apply unit
  rw [g]
  cases s <;> cases e0 : v (cell p (i+1) (t+p-1)) <;> cases e1 : v (cell p i t) <;> cases e2 : v (cell p (i+1) t) <;> cases e3 : v (cell p (i+2) t) <;> simp_all [rule]

theorem base3 (p : ℕ) (v : ℕ → Bool) (g : Grid p v) (i t : ℕ) (s : Bool) :
    Sat v (lit (cell p (i+1) (t+p-1)) s ||| (lit (cell p i t) false ||| (lit (cell p (i+1) t) false ||| (lit (cell p (i+2) t) true ||| (lit (cell p (i+1) (t+1)) s))))) := by
  by_cases h0 : v (cell p (i+1) (t+p-1)) = s
  · exact left (unit h0)
  apply right
  by_cases h1 : v (cell p i t) = false
  · exact left (unit h1)
  apply right
  by_cases h2 : v (cell p (i+1) t) = false
  · exact left (unit h2)
  apply right
  by_cases h3 : v (cell p (i+2) t) = true
  · exact left (unit h3)
  apply right
  apply unit
  rw [g]
  cases s <;> cases e0 : v (cell p (i+1) (t+p-1)) <;> cases e1 : v (cell p i t) <;> cases e2 : v (cell p (i+1) t) <;> cases e3 : v (cell p (i+2) t) <;> simp_all [rule]

set_option Elab.async false
/- The solver supplies hints. No trust in its unsatisfiability verdict is needed. -/
open Lean Elab Tactic Std.Tactic.BVDecide in
elab "replay_grid " v:ident g:ident lo:ident hi:ident p:num r:num d:num : tactic => withMainContext do
  let v := mkFVar (← getFVarId v)
  let g := mkFVar (← getFVarId g)
  let lo := mkFVar (← getFVarId lo)
  let hi := mkFVar (← getFVarId hi)
  let p := p.getNat
  let r := r.getNat
  let d := d.getNat
  let mut nodes : Array (Nat × Expr) := #[(0,lo),(2^(2*(r*p)+1),lo),(2^(2*(r*p+d)),hi)]
  let mut cnf := s!"p cnf {(2*r+1)*p} {2+8*(2*r-1)*p}\n{r*p+1} 0\n-{r*p+d+1} 0\n"
  for i in [:2*r-1] do
    for t in [:p] do
      let atSite := fun (a b : Nat) => Int.ofNat (a*p+b%p+1)
      let b := atSite (i+1) (t+p-1)
      let l := atSite i t
      let c := atSite (i+1) t
      let h := atSite (i+2) t
      let a := atSite (i+1) (t+1)
      for s in [(1:Int),-1] do
        let bit := mkConst (if s == 1 then ``Bool.true else ``Bool.false)
        for (lemmaName,xs) in [(``base0,[s*b,c,s*a]),(``base1,[s*b,-c,l,-s*a]),
            (``base2,[s*b,-c,-h,-s*a]),(``base3,[s*b,-l,-c,h,s*a])] do
          let mut mask := 0
          for x in xs do
            cnf := cnf ++ toString x ++ " "
            mask := mask ||| 2^(2*(x.natAbs-1)+(decide (0<x)).toNat)
          cnf := cnf ++ "0\n"
          let pf := mkAppN (mkConst lemmaName) #[mkRawNatLit p,v,g,mkRawNatLit i,mkRawNatLit t,bit]
          nodes := nodes.push (mask,pf)
  let proof ← IO.FS.withTempFile fun input src => IO.FS.withTempFile fun _ dst => do
    input.putStr cnf
    input.flush
    let prog := ((← IO.appPath).parent.get! / "cadical").withExtension System.FilePath.exeExtension
    let out ← IO.Process.output { cmd := prog.toString, args := #["--lrat","--plain",src.toString,dst.toString] }
    unless out.exitCode == 20 do throwError "no resolution certificate"
    LRAT.loadLRATProof dst
  let mut needed := Std.HashSet.emptyWithCapacity
  for action in proof.reverse do
    match action with
    | .addEmpty id hints => needed := (needed.insert id).insertMany hints
    | .addRup id _ hints => if needed.contains id then needed := needed.insertMany hints
    | _ => pure ()
  let store ← IO.mkRef nodes
  for action in proof do
    let (id,xs,hints) ← match action with
      | .addRup id xs hints => pure (id,xs,hints)
      | .addEmpty id hints => pure (id,#[],hints)
      | .del _ => continue
      | .addRat .. => throwError "unexpected RAT step"
    unless needed.contains id do
      store.modify (·.push (0,lo))
      continue
    let table ← store.get
    let mut known := 0
    for x in xs do
      known := known ||| 2^(2*(x.natAbs-1)+(decide (0<x)).toNat)
    let mut stack : Array (Nat × Nat) := #[]
    let mut acc := (0,lo)
    for k in hints do
      let node := table[k]!
      let delta := (known ||| node.1) ^^^ known
      if delta == 0 then
        acc := node
        break
      let pivot := delta.log2
      known := known ||| 2^(pivot ^^^ 1)
      stack := stack.push (k,pivot)
    if acc.1 == 0 then throwError "missing contradiction at clause {id}"
    for (k,pivot) in stack.reverse do
      unless acc.1.testBit (pivot ^^^ 1) do continue
      let (u,w) := if pivot%2 == 1 then (acc,table[k]!) else (table[k]!,acc)
      let term := mkAppN (mkConst ``resolve) #[v,mkRawNatLit u.1,mkRawNatLit w.1,
        mkRawNatLit (pivot/2),u.2,w.2]
      acc := ((u.1 ^^^ 2^(2*(pivot/2))) ||| (w.1 ^^^ 2^(2*(pivot/2)+1)),term)
    unless id == table.size do throwError "unexpected clause index"
    let args := #[v,g,lo,hi]
    let ty ← Lean.Meta.mkForallFVars args (mkApp2 (mkConst ``Sat) v (mkRawNatLit acc.1))
    let val ← Lean.Meta.mkLambdaFVars args acc.2
    let name ← Lean.Meta.mkAuxLemma [] ty val
    let pf := mkAppN (mkConst name) args
    store.modify (·.push (acc.1,pf))
  let (mask,term) := (← store.get).back!
  unless mask == 0 do throwError "nonempty final clause"
  closeMainGoalUsing `replay_grid fun _ _ => pure (mkApp2 (mkConst ``impossible) v term)

end RulePeriods

end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid66 (v : ℕ → Bool) (g : Grid 66 v)
    (lo : Sat v (lit (6*66) true)) (hi : Sat v (lit (6*66+6) false)) : False := by
  replay_grid v g lo hi 66 6 6

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid69 (v : ℕ → Bool) (g : Grid 69 v)
    (lo : Sat v (lit (6*69) true)) (hi : Sat v (lit (6*69+3) false)) : False := by
  replay_grid v g lo hi 69 6 3

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid72 (v : ℕ → Bool) (g : Grid 72 v)
    (lo : Sat v (lit (6*72) true)) (hi : Sat v (lit (6*72+12) false)) : False := by
  replay_grid v g lo hi 72 6 12

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid75 (v : ℕ → Bool) (g : Grid 75 v)
    (lo : Sat v (lit (6*75) true)) (hi : Sat v (lit (6*75+15) false)) : False := by
  replay_grid v g lo hi 75 6 15

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid78 (v : ℕ → Bool) (g : Grid 78 v)
    (lo : Sat v (lit (6*78) true)) (hi : Sat v (lit (6*78+6) false)) : False := by
  replay_grid v g lo hi 78 6 6

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid81 (v : ℕ → Bool) (g : Grid 81 v)
    (lo : Sat v (lit (6*81) true)) (hi : Sat v (lit (6*81+27) false)) : False := by
  replay_grid v g lo hi 81 6 27

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid84 (v : ℕ → Bool) (g : Grid 84 v)
    (lo : Sat v (lit (6*84) true)) (hi : Sat v (lit (6*84+12) false)) : False := by
  replay_grid v g lo hi 84 6 12

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid87 (v : ℕ → Bool) (g : Grid 87 v)
    (lo : Sat v (lit (6*87) true)) (hi : Sat v (lit (6*87+3) false)) : False := by
  replay_grid v g lo hi 87 6 3

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid90 (v : ℕ → Bool) (g : Grid 90 v)
    (lo : Sat v (lit (6*90) true)) (hi : Sat v (lit (6*90+30) false)) : False := by
  replay_grid v g lo hi 90 6 30

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid93 (v : ℕ → Bool) (g : Grid 93 v)
    (lo : Sat v (lit (6*93) true)) (hi : Sat v (lit (6*93+3) false)) : False := by
  replay_grid v g lo hi 93 6 3

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid96 (v : ℕ → Bool) (g : Grid 96 v)
    (lo : Sat v (lit (6*96) true)) (hi : Sat v (lit (6*96+12) false)) : False := by
  replay_grid v g lo hi 96 6 12

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid99 (v : ℕ → Bool) (g : Grid 99 v)
    (lo : Sat v (lit (6*99) true)) (hi : Sat v (lit (6*99+3) false)) : False := by
  replay_grid v g lo hi 99 6 3

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid102 (v : ℕ → Bool) (g : Grid 102 v)
    (lo : Sat v (lit (6*102) true)) (hi : Sat v (lit (6*102+6) false)) : False := by
  replay_grid v g lo hi 102 6 6

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid105 (v : ℕ → Bool) (g : Grid 105 v)
    (lo : Sat v (lit (7*105) true)) (hi : Sat v (lit (7*105+15) false)) : False := by
  replay_grid v g lo hi 105 7 15

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid111 (v : ℕ → Bool) (g : Grid 111 v)
    (lo : Sat v (lit (7*111) true)) (hi : Sat v (lit (7*111+3) false)) : False := by
  replay_grid v g lo hi 111 7 3

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid114 (v : ℕ → Bool) (g : Grid 114 v)
    (lo : Sat v (lit (7*114) true)) (hi : Sat v (lit (7*114+6) false)) : False := by
  replay_grid v g lo hi 114 7 6

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid117 (v : ℕ → Bool) (g : Grid 117 v)
    (lo : Sat v (lit (7*117) true)) (hi : Sat v (lit (7*117+3) false)) : False := by
  replay_grid v g lo hi 117 7 3

end RulePeriods
end

-- Certificate module
@[expose] public section
namespace RulePeriods

set_option Elab.async false

set_option maxHeartbeats 0 in
theorem grid120 (v : ℕ → Bool) (g : Grid 120 v)
    (lo : Sat v (lit (7*120) true)) (hi : Sat v (lit (7*120+60) false)) : False := by
  replay_grid v g lo hi 120 7 60

end RulePeriods
end

-- End certificates
@[expose] public section
namespace RulePeriods

private def bg (t : ℤ) : Bool := decide (t % 3 = 1)

private theorem bg_rule (t : ℤ) :
    bg (t+1) = rule (bg (t-1)) (bg t) (bg t) (bg t) := by
  unfold bg rule
  have h : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h with h|h|h
  · simp [h,show (t+1)%3=1 by omega,show (t-1)%3=2 by omega]
  · simp [h,show (t+1)%3=2 by omega,show (t-1)%3=0 by omega]
  · simp [h,show (t+1)%3=0 by omega,show (t-1)%3=1 by omega]

theorem multiple {x p} (h : Trajectory x) (s : FiniteSeed x) (r : Returns x p) : 3 ∣ p := by
  obtain ⟨b,hb⟩ := s
  have f (k : ℕ) (i : ℤ) (hi : b+k<i) :
      x i (k-1) = bg (k-1) ∧ x i k = bg k := by
    induction k generalizing i with
    | zero => exact hb i (Or.inr (by omega))
    | succ k ih =>
      rw [Int.natCast_succ,add_sub_cancel_right]
      obtain ⟨a,c⟩ := ih i (by omega)
      exact ⟨c,by rw [h,a,c,(ih (i-1) (by omega)).2,(ih (i+1) (by omega)).2,bg_rule]⟩
  obtain ⟨u,v⟩ := f p (b+p+1) (by omega)
  obtain ⟨a,c⟩ := hb (b+p+1) (Or.inr (by omega))
  rw [show (p:ℤ)-1 = -1+p by omega,r,a] at u
  rw [←zero_add (p:ℤ),r,zero_add,c] at v
  simp [bg] at u v
  omega

/-- Temporal bit masks for sites −3 through 8. The terminal columns
extend to both infinite tails. -/
private def index (i : ℤ) := min (i+3).toNat 11
private def tape (p : ℕ) (w : List ℕ) (i t : ℤ) : Bool :=
  (w.getD (index i) 0).testBit (t%p).toNat

private def Valid (p : ℕ) (w : List ℕ) : Prop :=
  ∀ j : Fin 14, ∀ k : Fin p,
    let i : ℤ := j.val - (4:ℤ)
    let t : ℤ := k.val
    tape p w i (t+1) = rule (tape p w i (t-1))
      (tape p w (i-1) t) (tape p w i t) (tape p w (i+1) t)

private def Start (p a b : ℕ) (w : List ℕ) : Prop :=
  ∀ j : Fin 12, let i := (j.val:ℤ)-3
    tape p w i (-1) = layer a i ∧ tape p w i 0 = layer b i

private def ExcludesShorter (p : ℕ) (w : List ℕ) : Prop :=
  ∀ d : Fin p, d.val = 0 ∨ ∃ j : Fin 12,
    let i : ℤ := j.val - (3:ℤ)
    tape p w i (-1+d.val) ≠ tape p w i (-1) ∨ tape p w i d.val ≠ tape p w i 0

private theorem valid {p : ℕ} {w : List ℕ} (hp : 0 < p) (h : Valid p w)
    : Trajectory (tape p w) := by
  intro i t
  have a : 0 ≤ t%(p:ℤ) := Int.emod_nonneg _ (by omega)
  have b : t%(p:ℤ) < p := Int.emod_lt_of_pos _ (by omega)
  let k : Fin p := ⟨(t%p).toNat,by omega⟩
  let j : Fin 14 := ⟨min (i+4).toNat 13,by omega⟩
  have e := h j k
  dsimp only [k,j,tape] at e
  rw [Int.toNat_of_nonneg a,Int.emod_add_emod,Int.emod_sub_emod,Int.emod_emod] at e
  have he : ∀ z : ℤ, -1 ≤ z → z ≤ 1 → index ((j.val:ℤ)-4+z) = index (i+z) := by
    intro z hz hz'
    unfold index;dsimp [j];omega
  have h0 := he 0 (by decide) (by decide)
  rw [add_zero,add_zero] at h0
  have h1 := he (-1) (by decide) (by decide)
  simp only [←sub_eq_add_neg] at h1
  rw [h0,h1,he 1 (by decide) (by decide)] at e
  exact e

private theorem witness (p a b : ℕ) (w : List ℕ) (hp : 0 < p)
    (h : Valid p w) (s : Start p a b w) (u : ExcludesShorter p w) : Realizes p a b := by
  have e (i : ℤ) : tape p w i (-1) = layer a i ∧ tape p w i 0 = layer b i := by
    let j : Fin 12 := ⟨index i,by unfold index;omega⟩
    have eq : index ((j.val:ℤ)-3) = index i := by unfold index; dsimp [j,index];omega
    have he (m : ℕ) : layer m ((j.val:ℤ)-3) = layer m i := by
      unfold layer
      by_cases h : 0 ≤ i ∧ i < 7
      · rw [show (j.val:ℤ)-3 = i by dsimp [j,index];omega]
      · simp only [h,show ¬(0 ≤ (j.val:ℤ)-3 ∧ (j.val:ℤ)-3 < 7) by dsimp [j,index];omega,ite_false]
    have f := s j
    dsimp only [tape] at f
    rw [eq,he,he] at f
    exact f
  refine ⟨tape p w,valid hp h,⟨8,?_⟩,⟨?_,?_⟩,e⟩
  · intro i hi
    simpa [layer,show ¬(0 ≤ i ∧ i < 7) by omega] using e i
  · intro i t
    unfold tape
    rw [Int.add_emod_right]
  · intro d hd he r
    rcases u ⟨d,he⟩ with a|⟨j,hj⟩
    · exact Nat.ne_of_gt hd a
    · dsimp only at hj
      rcases hj with e|e
      · exact e (r _ _)
      · exact e (by simpa using r (↑j.val-3) 0)

private theorem w3 : Realizes 3 0 0 := by
  apply witness 3 0 0 [
    2, 2, 2,
    2, 2, 2,
    2, 2, 2,
    2, 2, 2]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w6 : Realizes 6 3 0 := by
  apply witness 6 3 0 [
    18, 18, 30,
    36, 60, 18,
    18, 18, 18,
    18, 18, 18]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w12 : Realizes 12 6 1 := by
  apply witness 12 6 1 [
    1170, 1170, 2046,
    921, 2340, 3900,
    1170, 1170, 1170,
    1170, 1170, 1170]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w15 : Realizes 15 1 0 := by
  apply witness 15 1 0 [
    9362, 9362, 16286,
    20044, 9362, 9362,
    9362, 9362, 9362,
    9362, 9362, 9362]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w27 : Realizes 27 2 1 := by
  apply witness 27 2 1 [
    38347922, 38347922, 66715646,
    32663449, 82088740, 38347922,
    38347922, 38347922, 38347922,
    38347922, 38347922, 38347922]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w30 : Realizes 30 11 0 := by
  apply witness 30 11 0 [
    306783378, 306783378, 511305630,
    613566756, 1023408636, 423519474,
    614240868, 306783378, 306783378,
    306783378, 306783378, 306783378]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w54 : Realizes 54 50 1 := by
  apply witness 54 50 1 [
    5146971002709138, 5146971002709138, 8954422494887934,
    4384013946087321, 11017764259271460, 5146971002709138,
    8578285004515230, 10293942005418276, 17156570009030460,
    5146971002709138, 5146971002709138, 5146971002709138]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w60 : Realizes 60 22 1 := by
  apply witness 60 22 1 [
    329406144173384850, 329406144173384850, 576038436733970430,
    259301759644177305, 658812288346769700, 1098876656539400700,
    454750572935800050, 659536110595904100, 329406144173384850,
    329406144173384850, 329406144173384850, 329406144173384850]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w63 : Realizes 63 5 0 := by
  apply witness 63 5 0 [
    2635249153387078802, 2635249153387078802, 4584664407752703902,
    5703385832869756492, 2758804730838334610, 5270509616036616484,
    2635249153387078802, 2635249153387078802, 2635249153387078802,
    2635249153387078802, 2635249153387078802, 2635249153387078802]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

private theorem w108 : Realizes 108 110 5 := by
  apply witness 108 110 5 [
    92719586759550493366616005878930, 92719586759550493366616005878930, 162140405564137016605210553870334,
    72986956756876926829618240525209, 185439173519100986733232011757860, 324280404941594855543962454622015,
    308236114374968714484378158841420, 127495798602258365238874120428690, 185439173519100986733232011757860,
    309065289198501644555386686263100, 92719586759550493366616005878930, 92719586759550493366616005878930]
  · decide
  · unfold Valid; decide +kernel
  · unfold Start; decide +kernel
  · unfold ExcludesShorter; decide +kernel

theorem seedClaim : SeedClaim := by
  intro c h
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w3
  · exact w6
  · exact w12
  · exact w15
  · exact w27
  · exact w30
  · exact w54
  · exact w60
  · exact w63
  · exact w108

namespace Six

/-- The k-th bit describes the evolution from the k-th pair of six-bit rows. -/
private def allBits : ℕ := 2^4096 - 1
private def plane (j : ℕ) : ℕ := allBits / (2^(2^j)+1) * 2^(2^j)

set_option maxHeartbeats 0 in
private theorem planes : ∀ u v : Fin 64, ∀ j : Fin 12,
    (plane j.val).testBit (u.val*64+v.val) = (u.val*64+v.val).testBit j.val := by decide +kernel

/-- Sites −2 through 6. Both tails repeat the value at site −2. -/
private def ix (i : ℤ) : ℕ := if -1 ≤ i ∧ i ≤ 6 then (i+2).toNat else 0
private def atSite (w : List ℕ) (i : ℤ) := w.getD (ix i) 0
private def start (b : ℕ) : List ℕ :=
  [0,0,plane b,plane (b+1),plane (b+2),plane (b+3),plane (b+4),plane (b+5),0]

private def update (a b : List ℕ) (i : ℤ) : ℕ :=
  atSite a i ^^^ ((allBits ^^^ atSite b i) |||
    (atSite b (i-1) &&& (allBits ^^^ atSite b (i+1))))

private def step (a b : List ℕ) : List ℕ :=
  [update a b (-2), update a b (-1), update a b 0, update a b 1, update a b 2,
   update a b 3, update a b 4, update a b 5, update a b 6]

private def rows : ℕ → List ℕ × List ℕ
  | 0 => (start 0, start 6)
  | t+1 => let (a,b) := rows t; (b, step a b)

private def diff (w v : List ℕ) :=
  (List.range 9).foldl (fun m j => m ||| (w.getD j 0 ^^^ v.getD j 0)) 0

private def changed (t : ℕ) :=
  diff (rows t).1 (start 0) ||| diff (rows t).2 (start 6)

set_option maxHeartbeats 0 in
private theorem check :
    (changed 12 &&& changed 54) &&& (allBits ^^^ changed 108) = 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem edge : ∀ t : Fin 108, let (a,b) := rows t.val
    update a b (-3) = update a b (-2) ∧ update a b 7 = update a b (-2) := by
  decide +kernel

private theorem coding (f : ℕ → Bool) (n : ℕ) :
    ∃ k < 2^n, ∀ j < n, Nat.testBit k j = f j := by
  induction n generalizing f with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih (fun j => f (j+1))
    refine ⟨2*k + (f 0).toNat, by rw [Nat.pow_succ]; cases f 0 <;> simp <;> omega, ?_⟩
    rintro (_|j) hj
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      cases f 0 <;> simp
    · rw [Nat.testBit_succ,show (2*k + (f 0).toNat)/2 = k by cases f 0 <;> simp; omega]
      exact h _ (by omega)

private theorem initial {x : ℤ → ℤ → Bool} (a : ℤ)
    (ha : ∀ i, (i < a ∨ a + (6:ℕ) ≤ i) → x i (-1) = false ∧ x i 0 = false) :
    ∃ k < 4096, ∀ i : ℤ, x (a+i) (-1) = (atSite (start 0) i).testBit k ∧
      x (a+i) 0 = (atSite (start 6) i).testBit k := by
  let f (j : ℕ) := if j < 6 then x (a+j) (-1) else x (a+((j:ℤ)-6)) 0
  obtain ⟨k,hk,h⟩ := coding f 12
  change k < 4096 at hk
  have eq (j : ℕ) (hj : j < 12) : (plane j).testBit k = f j := by
    have q := planes ⟨k/64,by omega⟩ ⟨k%64,by omega⟩ ⟨j,hj⟩
    dsimp at q
    rw [show k/64*64+k%64=k by omega] at q
    exact q.trans (h _ hj)
  refine ⟨k,hk,?_⟩
  intro i
  by_cases hi : 0 ≤ i ∧ i < 6
  · have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [atSite, ix, start, List.getD, eq, f]
  · obtain ⟨u,v⟩ := ha (a+i) (by omega)
    rw [u,v]
    by_cases q : i = -1 ∨ i = 6
    · rcases q with rfl|rfl <;> simp [atSite,ix,start,List.getD]
    · simp [atSite,ix,show ¬(-1 ≤ i ∧ i ≤ 6) by omega,start,List.getD]

private theorem step_at {t : ℕ} (ht : t < 108) (i : ℤ) :
    atSite (rows (t+1)).2 i = update (rows t).1 (rows t).2 i := by
  have h := edge ⟨t,ht⟩
  change update (rows t).1 (rows t).2 (-3) = _ ∧ update (rows t).1 (rows t).2 7 = _ at h
  change atSite (step (rows t).1 (rows t).2) i = _
  have e : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i < -2 ∨ 7 < i := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|u|u
  all_goals try rfl
  · exact h.2.symm
  all_goals
    rw [show atSite (step (rows t).1 (rows t).2) i = update (rows t).1 (rows t).2 (-2) by
      unfold atSite ix; rw [ite_eq_right (by omega)]; rfl]
    refine h.1.symm.trans ?_
    simp [update, atSite, ix, show ¬(-1 ≤ i ∧ i ≤ 6) by omega,
      show ¬(-1 ≤ i-1 ∧ i-1 ≤ 6) by omega, show ¬(-1 ≤ i+1 ∧ i+1 ≤ 6) by omega]

private theorem diff_bit (w v : List ℕ) (k : ℕ) :
    (diff w v).testBit k = false ↔
      ∀ i : ℤ, (atSite w i).testBit k = (atSite v i).testBit k := by
  have fold (l : List ℕ) (m : ℕ) :
      (l.foldl (fun s j => s ||| (w.getD j 0 ^^^ v.getD j 0)) m).testBit k = false ↔
      m.testBit k = false ∧ ∀ j ∈ l, (w.getD j 0).testBit k = (v.getD j 0).testBit k := by
    induction l generalizing m with
    | nil => simp
    | cons j l ih => rw [List.foldl_cons, ih]; simp [and_assoc]
  unfold diff
  rw [fold]
  simp only [Nat.zero_testBit, true_and, List.mem_range]
  constructor
  · exact fun h i => h (ix i) (by unfold ix; split <;> omega)
  · intro h j hj
    specialize h (j-2)
    unfold atSite at h
    rwa [show ix (j-2) = j by unfold ix; split <;> omega] at h

private theorem returns_of_pair {x : ℤ → ℤ → Bool} {p : ℕ} (hx : Trajectory x)
    (h : ∀ i, x i (-1+p) = x i (-1) ∧ x i (0+p) = x i 0) : Returns x p := by
  let E (t : ℤ) := ∀ i, x i (t+p) = x i t
  have step (t : ℤ) (e : E t) : E (t-1) ↔ E (t+1) := by
    have q (i : ℤ) : x i (t+1+p) = x i (t+1) ↔ x i (t-1+p) = x i (t-1) := by
      rw [show t+1+(p:ℤ)=t+p+1 by omega, hx, hx, e, e, e,
        show t+(p:ℤ)-1=t-1+p by omega]
      simp [rule]
    exact ⟨fun a i => (q i).mpr (a i),fun a i => (q i).mp (a i)⟩
  have pair (n : ℕ) : E (n-1) ∧ E n ∧ E (-(n:ℤ)-1) ∧ E (-(n:ℤ)) := by
    induction n with
    | zero =>
      simp only [Int.natCast_zero,neg_zero]
      exact ⟨fun i => (h i).1,fun i => (h i).2,fun i => (h i).1,fun i => (h i).2⟩
    | succ n ih =>
      rw [Int.natCast_succ,add_sub_cancel_right,show -((n:ℤ)+1) = -n-1 by omega]
      refine ⟨ih.2.1,(step _ ih.2.1).mp ih.1,(step _ ih.2.2.1).mpr ?_,ih.2.2.1⟩
      rw [sub_add_cancel]; exact ih.2.2.2
  intro i t
  by_cases ht : 0 ≤ t
  · simpa only [show (t.toNat:ℤ) = t by omega] using (pair t.toNat).2.1 i
  · simpa only [show -((-t).toNat:ℤ) = t by omega] using (pair (-t).toNat).2.2.2 i

theorem excluded (x : ℤ → ℤ → Bool) (hx : Trajectory x) (hs : Fits x 6) :
    ¬ Least x 108 := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨k,hk,h0⟩ := initial a ha
  have full : allBits.testBit k = true := by
    unfold allBits; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
  have sim (t : ℕ) (ht : t ≤ 108) (i : ℤ) :
      x (a+i) (t-1) = (atSite (rows t).1 i).testBit k ∧
      x (a+i) t = (atSite (rows t).2 i).testBit k := by
    induction t generalizing i with
    | zero => exact h0 i
    | succ t ih =>
      rw [Int.natCast_succ, add_sub_cancel_right]
      specialize ih (by omega)
      refine ⟨(ih i).2,?_⟩
      rw [hx, step_at (by omega), Int.add_sub_assoc, Int.add_assoc]
      simp [update,rule,full,ih]
  have iff_return (t : ℕ) (ht : t ≤ 108) :
      (changed t).testBit k = false ↔ Returns x t := by
    unfold changed
    rw [Nat.testBit_or,Bool.or_eq_false_iff,diff_bit,diff_bit]
    constructor
    · rintro ⟨u,v⟩
      apply returns_of_pair hx
      intro i
      obtain ⟨j,rfl⟩ : ∃ j, i = a+j := ⟨i-a,by omega⟩
      rw [show -1+(t:ℤ)=t-1 by omega,zero_add,(sim t ht j).1,(sim t ht j).2,
        (h0 j).1,(h0 j).2]
      exact ⟨u j,v j⟩
    · intro r
      constructor <;> intro i
      · rw [← (sim t ht i).1,← (h0 i).1,show (t:ℤ)-1= -1+t by omega,r]
      · rw [← (sim t ht i).2,← (h0 i).2]; simpa using r (a+i) 0
  rintro ⟨ret,minimal⟩
  have h12 := mt (iff_return 12 (by decide)).mp (minimal 12 (by decide) (by decide))
  have h54 := mt (iff_return 54 (by decide)).mp (minimal 54 (by decide) (by decide))
  have h108 := (iff_return 108 (by decide)).mpr ret
  have contra := congrArg (fun n : ℕ => n.testBit k) check
  simp [full,h108,Bool.eq_true_of_not_eq_false h12,Bool.eq_true_of_not_eq_false h54] at contra

end Six
#print axioms Six.excluded

theorem width : Width := by
  refine ⟨?_,Six.excluded⟩
  intro p h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,hx,_,hmin,hseed⟩ := seedClaim c hc
  refine ⟨x,hx,⟨0,?_⟩,hmin⟩
  intro i hi
  rw [(hseed i).1,(hseed i).2]
  simp [layer,show ¬(0 ≤ i ∧ i < 7) by omega]

private theorem attainable {p : ℕ} (h : p ∈ periods) :
    ∃ x, Trajectory x ∧ FiniteSeed x ∧ Least x p := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,hx,hs,hp,_⟩ := seedClaim c hc
  exact ⟨x,hx,hs,hp⟩

#print axioms seedClaim
#print axioms width

private theorem descend {x : ℤ → ℤ → Bool} {p d r : ℕ} (hx : Trajectory x)
    (hp : Returns x p) (hpositive : 0 < p) (hd : 0 < d) (lt : d < p) (he : d ∣ p)
    (test : ∀ v, Grid p v → Sat v (lit (r*p) true) → Sat v (lit (r*p+d) false) → False) :
    Returns x d := by
  have hpos : 0 < p := hpositive
  intro i t
  have advance (u : ℤ) (hu : x i u = true) : x i (u+d) = true := by
    let v := fun n : ℕ => x (i-r+(n/p : ℕ)) (u+(n%p : ℕ))
    have reduce (j k : ℕ) : v (cell p j k) = x (i-r+j) (u+k) := by
      have per (n : ℕ) : x (i-r+j) (u+(k%p : ℕ)+(n:ℤ)*p) = x (i-r+j) (u+(k%p : ℕ)) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, hp, ih]
      have h := per (k/p)
      rw [Int.add_assoc, ← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div' k p] at h
      have h1 : (j*p+k%p)/p = j := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt k hpos), Nat.zero_add]
      have h2 : (j*p+k%p)%p = k%p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
      simp only [v, cell, h1, h2, h]
    have g : Grid p v := by
      intro j k
      simp only [reduce]
      have h := hx (i-r+((j+1 : ℕ) : ℤ)) (u+k)
      rw [show u+((k+1 : ℕ) : ℤ) = u+k+1 by omega, h]
      rw [show u+((k+p-1 : ℕ) : ℤ) = u+k-1+p by omega, hp]
      congr 2 <;> omega
    have h0 := reduce r 0
    have h1 := reduce r d
    simp only [cell, Nat.zero_mod, Nat.add_zero, Int.natCast_zero, Int.add_zero,
      Int.sub_add_cancel, Nat.mod_eq_of_lt (show d < p from lt), hu] at h0 h1
    cases e : x i (u+d) with
    | true => rfl
    | false => exact False.elim (test v g (unit h0) (unit (h1.trans e)))
  cases h : x i t with
  | true => exact advance t h
  | false =>
    cases f : x i (t+d) with
    | false => rfl
    | true =>
      obtain ⟨k,hk⟩ := he
      have a (j : ℕ) : x i (t+(j+1:ℕ)*d) = true := by
        induction j with
        | zero => simpa using f
        | succ j ih =>
          rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
          exact advance _ ih
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by intro e; simp [e] at hk; omega)
      have y := a j
      rw [← Int.natCast_mul,Nat.mul_comm,← hk,hp,h] at y
      contradiction

private theorem multiple_return {x : ℤ → ℤ → Bool} {p m : ℕ}
    (hp : Returns x p) (hd : p ∣ m) : Returns x m := by
  obtain ⟨k,rfl⟩ := hd
  intro i t
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,Int.natCast_add,← Int.add_assoc,hp,ih]

private theorem divides {x : ℤ → ℤ → Bool} {p d : ℕ} (hp : 0 < p)
    (h : Least x p) (r : Returns x d) : p ∣ d := by
  have e : Returns x (d%p) := by
    intro i t
    have a := multiple_return h.1 (dvd_mul_right p (d/p)) i (t+(d%p : ℕ))
    rw [Int.add_assoc,← Int.natCast_add,Nat.mod_add_div] at a
    exact a.symm.trans (r i t)
  exact Nat.dvd_of_mod_eq_zero (by
    by_contra he
    exact h.2 _ (Nat.pos_of_ne_zero he) (Nat.mod_lt _ hp) e)


private theorem classify (p : ℕ) (hl : 1 ≤ p) (hu : p ≤ 120) (hm : 3 ∣ p)
    (h66 : p ∣ 66 → p ∣ 6)
    (h69 : p ∣ 69 → p ∣ 3)
    (h72 : p ∣ 72 → p ∣ 12)
    (h75 : p ∣ 75 → p ∣ 15)
    (h78 : p ∣ 78 → p ∣ 6)
    (h81 : p ∣ 81 → p ∣ 27)
    (h84 : p ∣ 84 → p ∣ 12)
    (h87 : p ∣ 87 → p ∣ 3)
    (h90 : p ∣ 90 → p ∣ 30)
    (h93 : p ∣ 93 → p ∣ 3)
    (h96 : p ∣ 96 → p ∣ 12)
    (h99 : p ∣ 99 → p ∣ 3)
    (h102 : p ∣ 102 → p ∣ 6)
    (h105 : p ∣ 105 → p ∣ 15)
    (h111 : p ∣ 111 → p ∣ 3)
    (h114 : p ∣ 114 → p ∣ 6)
    (h117 : p ∣ 117 → p ∣ 3)
    (h120 : p ∣ 120 → p ∣ 60) : p ∈ periods := by
  have ne9 : p ≠ 9 := by rintro rfl; exact (by decide : ¬ 9 ∣ 12) (h72 (by decide))
  have ne18 : p ≠ 18 := by rintro rfl; exact (by decide : ¬ 18 ∣ 12) (h72 (by decide))
  have ne21 : p ≠ 21 := by rintro rfl; exact (by decide : ¬ 21 ∣ 12) (h84 (by decide))
  have ne24 : p ≠ 24 := by rintro rfl; exact (by decide : ¬ 24 ∣ 12) (h72 (by decide))
  have ne33 : p ≠ 33 := by rintro rfl; exact (by decide : ¬ 33 ∣ 6) (h66 (by decide))
  have ne36 : p ≠ 36 := by rintro rfl; exact (by decide : ¬ 36 ∣ 12) (h72 (by decide))
  have ne39 : p ≠ 39 := by rintro rfl; exact (by decide : ¬ 39 ∣ 6) (h78 (by decide))
  have ne42 : p ≠ 42 := by rintro rfl; exact (by decide : ¬ 42 ∣ 12) (h84 (by decide))
  have ne45 : p ≠ 45 := by rintro rfl; exact (by decide : ¬ 45 ∣ 30) (h90 (by decide))
  have ne48 : p ≠ 48 := by rintro rfl; exact (by decide : ¬ 48 ∣ 12) (h96 (by decide))
  have ne51 : p ≠ 51 := by rintro rfl; exact (by decide : ¬ 51 ∣ 6) (h102 (by decide))
  have ne57 : p ≠ 57 := by rintro rfl; exact (by decide : ¬ 57 ∣ 6) (h114 (by decide))
  have ne66 : p ≠ 66 := by rintro rfl; exact (by decide : ¬ 66 ∣ 6) (h66 (by decide))
  have ne69 : p ≠ 69 := by rintro rfl; exact (by decide : ¬ 69 ∣ 3) (h69 (by decide))
  have ne72 : p ≠ 72 := by rintro rfl; exact (by decide : ¬ 72 ∣ 12) (h72 (by decide))
  have ne75 : p ≠ 75 := by rintro rfl; exact (by decide : ¬ 75 ∣ 15) (h75 (by decide))
  have ne78 : p ≠ 78 := by rintro rfl; exact (by decide : ¬ 78 ∣ 6) (h78 (by decide))
  have ne81 : p ≠ 81 := by rintro rfl; exact (by decide : ¬ 81 ∣ 27) (h81 (by decide))
  have ne84 : p ≠ 84 := by rintro rfl; exact (by decide : ¬ 84 ∣ 12) (h84 (by decide))
  have ne87 : p ≠ 87 := by rintro rfl; exact (by decide : ¬ 87 ∣ 3) (h87 (by decide))
  have ne90 : p ≠ 90 := by rintro rfl; exact (by decide : ¬ 90 ∣ 30) (h90 (by decide))
  have ne93 : p ≠ 93 := by rintro rfl; exact (by decide : ¬ 93 ∣ 3) (h93 (by decide))
  have ne96 : p ≠ 96 := by rintro rfl; exact (by decide : ¬ 96 ∣ 12) (h96 (by decide))
  have ne99 : p ≠ 99 := by rintro rfl; exact (by decide : ¬ 99 ∣ 3) (h99 (by decide))
  have ne102 : p ≠ 102 := by rintro rfl; exact (by decide : ¬ 102 ∣ 6) (h102 (by decide))
  have ne105 : p ≠ 105 := by rintro rfl; exact (by decide : ¬ 105 ∣ 15) (h105 (by decide))
  have ne111 : p ≠ 111 := by rintro rfl; exact (by decide : ¬ 111 ∣ 3) (h111 (by decide))
  have ne114 : p ≠ 114 := by rintro rfl; exact (by decide : ¬ 114 ∣ 6) (h114 (by decide))
  have ne117 : p ≠ 117 := by rintro rfl; exact (by decide : ¬ 117 ∣ 3) (h117 (by decide))
  have ne120 : p ≠ 120 := by rintro rfl; exact (by decide : ¬ 120 ∣ 60) (h120 (by decide))
  change p ∈ [3, 6, 12, 15, 27, 30, 54, 60, 63, 108]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem unrestricted : Unrestricted := by
  intro p hl hu hm
  constructor
  · rintro ⟨x,hx,h⟩
    apply classify p hl hu hm
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid66)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid69)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid72)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid75)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid78)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid81)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid84)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid87)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid90)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid93)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid96)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid99)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid102)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid105)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid111)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid114)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid117)
    · intro e
      exact divides hl h (descend hx (multiple_return h.1 e) (by decide) (by decide)
        (by decide) (by decide) grid120)
  · intro h
    obtain ⟨x,hx,_,hp⟩ := attainable h
    exact ⟨x,hx,hp⟩

theorem classification : Classification := by
  intro p hl hu
  refine ⟨?_,attainable⟩
  rintro ⟨x,hx,hs,hp⟩
  exact (unrestricted p hl hu (multiple hx hs hp.1)).mp ⟨x,hx,hp⟩

theorem gap (x : ℤ → ℤ → Bool) (hx : Trajectory x) (hs : FiniteSeed x)
    (p : ℕ) (hp : Least x p) (h : 63 < p) : 108 ≤ p := by
  by_contra he
  have mem := (classification p (by omega) (by omega)).mp ⟨x,hx,hs,hp⟩
  change p ∈ [3, 6, 12, 15, 27, 30, 54, 60, 63, 108] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  omega

#print axioms multiple
#print axioms unrestricted
#print axioms classification
#print axioms gap

end RulePeriods
end
