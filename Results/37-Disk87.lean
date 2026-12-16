/-
Heilbronn triangles in a disk

There are 87 points in the unit disk for which every triangle has area greater than 0.000858818373 times the area of the disk.

---

The minimum doubled area is exactly 5396114986337229046419 / 10^24.
The coordinates are integer numerators with common denominator 10^12.
The starting configuration was the 88-point construction of Nathan
Sudermann-Merx with an improvement by Ethan Hendren.
https://math.tejstead.com/heilbronn/circle/88/points.txt
https://math.tejstead.com/heilbronn/circle/87/points.txt

Lean 4.36.0
Mathlib 4.36.0 (leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Disk87

abbrev Point := ℤ × ℤ
def scale : ℕ := 10^12
def minimum : ℕ := 5396114986337229046419

def det (a b c : Point) : ℕ :=
  ((b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)).natAbs

def points : List Point := [
  (217519077051, -213125684862),
  (306525298581, -232873822),
  (219402527779, 212248793772),
  (7142482539, 302321303016),
  (-206586679912, 214481441710),
  (-296048483193, 1893096062),
  (-209013212773, -212390789960),
  (4533332451, -300301985465),
  (750746464586, -660320909653),
  (997283079134, 60784502464),
  (666964134744, 743167537548),
  (-54163392921, 998532086047),
  (-746117319456, 665783258122),
  (-997768606167, -56500486403),
  (-661142228404, -750260590608),
  (68899936833, -997020927870),
  (-750430007682, -660757978719),
  (-61921408241, -998081028374),
  (660596534798, -750352311077),
  (997351995066, -66013437787),
  (755661184476, 654962727393),
  (71290183935, 997455617897),
  (-656228952256, 754252875051),
  (-997555914581, 69872722022),
  (822878204064, -226819818854),
  (746181931458, 416758886418),
  (235130319610, 820162689912),
  (-413604831631, 745549722210),
  (-820071690400, 231796531018),
  (-742897945832, -420700056483),
  (-225125346670, -823018235131),
  (423131870129, -742550595994),
  (-821193322004, -223987161603),
  (-419313784101, -742414348817),
  (229182143308, -822513823829),
  (741848107749, -422142924855),
  (825734533671, 223902591916),
  (429569826171, 738697116814),
  (-219381762130, 823997396571),
  (-738789300906, 426667886507),
  (-537502957430, -784660183417),
  (177327039060, -935468958245),
  (783706461244, -541471868116),
  (935939156268, 171174590276),
  (543284444314, 778440540585),
  (-165813651636, 937043009852),
  (-781300231740, 542820684816),
  (-935011406548, -169808084606),
  (538740344020, -784664487105),
  (936662970246, -172880208941),
  (789290014821, 532319669278),
  (181979067594, 934176679042),
  (-531437285863, 788552399722),
  (-934159199926, 181177548431),
  (-785123012800, -536352205091),
  (-173588563630, -935073514518),
  (596064888968, -155178577298),
  (533188871902, 309576306422),
  (159138282809, 591815063215),
  (-305684259981, 529241947076),
  (-589535681668, 156902222901),
  (-524360255517, -310294849201),
  (-149695248365, -593402382896),
  (315006837237, -527896842863),
  (-590781077139, -148525658938),
  (-309536353122, -526702163516),
  (155792674403, -593812393255),
  (531404327772, -310690522668),
  (598021132228, 150679145141),
  (319451780666, 524608232908),
  (-144711417809, 595926832279),
  (-523081647438, 314978308795),
  (465412962007, -883840613018),
  (954920659838, -296861134897),
  (887185195507, 458657273141),
  (305132322178, 951751253681),
  (-457412393964, 886795731747),
  (-952002201029, 303288825743),
  (-884235169116, -462907047913),
  (-295901730105, -953324759523),
  (-464242220286, -884402473397),
  (298808125955, -953549199632),
  (884113617465, -467271988687),
  (954212257912, 292162898077),
  (-287466655255, 956643050883),
  (-881030828577, 470175489617),
  (-953719989631, -291649515820)]

def Claim : Prop :=
  points.length = 87 ∧ points.Nodup ∧
  (∀ p ∈ points, p.1^2 + p.2^2 ≤ (scale : ℤ)^2) ∧
  (∀ i j k : Fin points.length, i < j → j < k →
    minimum ≤ det points[i] points[j] points[k]) ∧
  det points[20] points[21] points[51] = minimum ∧
  (0.000858818373 : ℝ) * Real.pi * (2 * (scale : ℝ)^2) < minimum

end Disk87

/-! ## Proofs -/

namespace Disk87

private def pairs (a : Point) : List Point → Bool
  | [] => true
  | b :: bs => bs.all (fun c => decide (minimum ≤ det a b c)) && pairs a bs

private def triples : List Point → Bool
  | [] => true
  | a :: as => pairs a as && triples as

private theorem pairs_ok (a : Point) (l : List Point) (h : pairs a l = true)
    (j k : ℕ) (hj : j < l.length) (hk : k < l.length) (hjk : j < k) :
    minimum ≤ det a l[j] l[k] := by
  induction l generalizing j k with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [pairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => omega
    | succ k =>
      simp only [List.length_cons] at hj hk
      cases j with
      | zero =>
        simpa using h.1 bs[k] (List.getElem_mem (by omega : k < bs.length))
      | succ j =>
        simpa using ih h.2 j k (by omega) (by omega) (by omega)

private theorem triples_ok (l : List Point) (h : triples l = true)
    (i j k : ℕ) (hi : i < l.length) (hj : j < l.length) (hk : k < l.length)
    (hij : i < j) (hjk : j < k) : minimum ≤ det l[i] l[j] l[k] := by
  induction l generalizing i j k with
  | nil => simp at hi
  | cons a as ih =>
    simp only [triples, Bool.and_eq_true] at h
    simp only [List.length_cons] at hi hj hk
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => omega
      | succ k =>
        cases i with
        | zero => simpa using pairs_ok a as h.1 j k (by omega) (by omega) (by omega)
        | succ i => simpa using ih h.2 i j k (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem verified : triples points = true := by decide +kernel

theorem result : Claim := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel, ?_⟩
  · have h : points.all (fun p => decide (p.1^2 + p.2^2 ≤ (scale : ℤ)^2)) = true := by
      decide +kernel
    simpa [List.all_eq_true] using h
  · intro i j k hij hjk
    exact triples_ok points verified i j k i.isLt j.isLt k.isLt hij hjk
  · norm_num [scale, minimum]
    linarith [Real.pi_lt_d20]

#print axioms result
end Disk87
