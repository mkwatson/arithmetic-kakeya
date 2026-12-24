module

public import KatzTao.Remote

@[expose] public section
/-! Error accounting for the three cuts. -/
noncomputable section
open C3b Real Finset
namespace KatzTao.Adv.Path
open Flow AP

/-- Starting value for the iteration of the exponent. -/
def start : ℝ := 596968 / 10 ^ 6

/-- Upper endpoint of the working interval. -/
def upper : ℝ := 59702431 / 10 ^ 8

/-- Reciprocal of the desired projection exponent. -/
def target : ℝ := 2849 / 4772

/-- Numerical coefficient in the three-cut estimate. -/
def width : ℝ := 806679 / 10 ^ 6

/-- Entropy charge per unit of direction entropy. -/
def rate : ℝ := 2224 / 10 ^ 5

/-- Allowance for revealing the extra observation. -/
def budgetY : ℝ := 3667 / 10 ^ 7

/-- Cubic remainder after accounting for the observation budget and the error. -/
def residual (p : ℝ) := cubic p + (1 - p) * budgetY - eps

/-- Spend the remaining inner error budget at the outer cut. -/
def T (p : ℝ) := p + residual p / (3 + 2 * p - 2 * p ^ 2)

/-- Numerical hypotheses on the current exponent in the iteration. -/
structure Zone (p : ℝ) : Prop where
  lo : 596968 / 10 ^ 6 ≤ p
  hi : p ≤ upper

variable {p h m q y b n d v r : ℝ}

lemma Zone.range (z : Zone p) : Range p := by
  have t := z.hi
  unfold upper at t
  constructor <;> linarith [z.lo]

lemma Zone.denom (z : Zone p) : 3 ≤ 3 + 2 * p - 2 * p ^ 2 ∧ 3 + 2 * p - 2 * p ^ 2 ≤ 4 := by
  constructor <;> nlinarith [z.range.pos, z.range.lt, sq_nonneg (p - 1 / 2)]

lemma Zone.bounds (z : Zone p) :
    40297568 / 10 ^ 8 ≤ 1 - p ∧ 1 - p ≤ 404 / 1000 ∧ T p ≤ 597025 / 10 ^ 6 := by
  have t := z.hi
  unfold upper at t
  refine ⟨by linarith, by linarith [z.lo], ?_⟩
  have diff : 4 * (upper + p) - 2 * (upper ^ 2 + upper * p + p ^ 2) + budgetY ≤ 3 := by
    unfold upper budgetY
    nlinarith [z.lo]
  have f : residual upper ≤ 0 := by unfold residual upper cubic budgetY eps; norm_num
  have v : residual p ≤ 3 * (upper - p) := by
    unfold residual cubic at *
    linarith only [mul_le_mul_of_nonneg_right diff (sub_nonneg.mpr z.hi), f]
  refine le_trans (b := upper) ?_ (by unfold upper; norm_num)
  unfold T
  rw [add_comm, ← le_sub_iff_add_le]
  apply (div_le_iff₀ (by linarith [z.denom.1] : 0 < 3 + 2 * p - 2 * p ^ 2)).mpr
  linarith only [v, mul_le_mul_of_nonneg_right z.denom.1 (sub_nonneg.mpr z.hi)]

lemma Zone.cubic (z : Zone p) : -147774 / 10 ^ 9 ≤ Adv.cubic p := by
  have b : Range upper := by constructor <;> unfold upper <;> norm_num
  exact (by unfold Adv.cubic upper; norm_num : -(147774 : ℝ) / 10 ^ 9 ≤ Adv.cubic upper).trans
    (polynomial_order z.range.lo z.hi b.hi)

lemma Zone.capacity (z : Zone p) (up : m ≤ T p * h) :
    slack p h m + eps * h ≤ (1 - p) * budgetY * h := by
  have pos : 0 < 3 + 2 * p - 2 * p ^ 2 := by linarith [z.denom.1]
  have eq : (3 + 2 * p - 2 * p ^ 2) * T p = (3 + 2 * p - 2 * p ^ 2) * p + residual p := by
    rw [T, mul_add, mul_div_cancel₀ _ pos.ne']
  unfold slack
  unfold residual at eq
  linarith only [mul_le_mul_of_nonneg_left up pos.le, congrArg (fun x => x * h) eq]

/-- Residual level after subtracting the cost of the observation. -/
def levelAt (p h m q y : ℝ) := m + roof p h m (q + eps * h) - y

set_option maxHeartbeats 600000

lemma balance (z : Zone p) (pos : 0 < h) (lo : p * h ≤ m) (up : m ≤ T p * h)
    (qr : q ≤ 2 * m) (yl : h - (2 * m - q) ≤ y)
    (mass : 3 * h - 2 * m - y ≤ b) (top : p * b ≤ n)
    (eq : n = levelAt p h m q y) :
    0 < b ∧ b ≤ width * h ∧ n ≤ 2 * b ∧
    n - p * b + 2 / 5 * (y - h + (2 * m - q)) ≤ budgetY * h := by
  have cap := z.capacity up
  have s := sub_pos.mpr z.range.lt
  have hq := sub_nonneg.mpr qr
  have hv : 0 ≤ y - h + (2 * m - q) := by linarith only [yl]
  have a := z.bounds.1
  have t : (1 - p) * roof p h m (q + eps * h) = q + eps * h - p * (2 * h - m) :=
    mul_div_cancel₀ _ s.ne'
  have id : (1 - p) * (n - p * (2 * (h - m))) + (1 - p) * (y - h + (2 * m - q)) + p * (2 * m - q) =
      slack p h m + eps * h := by
    rw [eq]
    unfold levelAt slack cubic
    linarith only [t]
  have paid : (1 - p) * (n - p * b) + (1 - p) ^ 2 * (y - h + (2 * m - q)) + (1 - (1 - p) ^ 2) * (2 *
      m - q) ≤
      slack p h m + eps * h := by
    linarith only [id, mul_le_mul_of_nonneg_left mass (mul_nonneg s.le z.range.pos.le)]
  have a' : 2 / 5 * (1 - p) ≤ (1 - p) ^ 2 :=
    by nlinarith only [mul_nonneg s.le (show 0 ≤ 1 - p - 2 / 5 by linarith only [a])]
  have e : n - p * b + 2 / 5 * (y - h + (2 * m - q)) ≤ budgetY * h := by
    apply le_of_mul_le_mul_left _ s
    linarith only [paid, cap, mul_le_mul_of_nonneg_right a' hv,
      mul_nonneg (sub_nonneg.mpr (z.range.sq.2.trans (by norm_num : (1 : ℝ) / 5 ≤ 1))) hq]
  have val : budgetY = 3667 / 10 ^ 7 := rfl
  have b0 : 4 / 5 * h ≤ b := by
    linarith only [congrArg (fun x => x * h) val, mass, top, e, hv, hq, up,
        mul_le_mul_of_nonneg_right z.bounds.2.2 pos.le, pos]
  have bp : 0 < b := by linarith only [b0, pos]
  refine ⟨bp, ?_, by linarith only [congrArg (fun x => x * h) val,
      mul_le_mul_of_nonneg_right z.range.hi bp.le, e, hv, b0, pos], e⟩
  have gap : p * b - p * (2 * (h - m)) ≤ budgetY * h := by
    apply le_of_mul_le_mul_left _ s
    linarith only [id, cap, pos, mul_nonneg z.range.pos.le hq, mul_nonneg s.le hv,
      mul_le_mul_of_nonneg_left top s.le]
  unfold width
  by_contra! bad
  have dif : 615 / 10 ^ 6 * h < b - 2 * (h - m) := by
    linarith only [pos, bad, lo, mul_le_mul_of_nonneg_right z.lo pos.le]
  linarith only [congrArg (fun x => x * h) val, gap, mul_lt_mul_of_pos_left dif z.range.pos,
      mul_le_mul_of_nonneg_right z.lo pos.le, pos]

lemma charge (z : Zone p) (pos : 0 < h) (bp : 0 < b) (bw : b ≤ width * h)
    (v0 : 0 ≤ v) (r0 : 0 ≤ r) (ne : p * b ≤ n)
    (paid : n - p * b + 2 / 5 * v ≤ budgetY * h) :
    growth p b n r + 12 * (v + r) ≤ rate * h := by
  have s := sub_pos.mpr z.range.lt
  have id : (1 - p) ^ 3 * growth p b n r =
      (4 - p ^ 2) * (n - p * b) + (eps - cubic p) * b - (1 - p * (1 - p) ^ 2) * r := by
    have u := s.ne'
    unfold growth slack
    field_simp
    ring
  have c : 4 - p ^ 2 ≤ 364363 / 10 ^ 5 := by nlinarith [z.lo]
  have f : eps - cubic p ≤ 1477741 / 10 ^ 10 := by
    unfold eps
    linarith only [z.cubic, z.hi]
  have l : 654389 / 10 ^ 7 ≤ (1 - p) ^ 3 := (by norm_num : (654389 : ℝ) / 10 ^ 7 ≤
      (40297568 / 10 ^ 8) ^ 3).trans
    (pow_le_pow_left₀ (by norm_num) z.bounds.1 3)
  have u : 12 * (1 - p) ^ 3 ≤ 4 / 5 := by
    have g := pow_le_pow_left₀ s.le z.bounds.2.1 3
    linarith only [g]
  have k : 4 / 5 ≤ 1 - p * (1 - p) ^ 2 := by
    linarith only [z.range.sq.2, mul_nonneg s.le (sq_nonneg (1 - p))]
  by_contra! bad
  unfold width at bw
  unfold budgetY at paid
  unfold rate at bad
  linarith only [id, pos, paid, bw, mul_le_mul_of_nonneg_right c (sub_nonneg.mpr ne),
    mul_le_mul_of_nonneg_right f bp.le, mul_le_mul_of_nonneg_right l pos.le,
    mul_le_mul_of_nonneg_right u (add_nonneg v0 r0), mul_le_mul_of_nonneg_right k r0,
    mul_lt_mul_of_pos_left bad (pow_pos s 3), v0]

end KatzTao.Adv.Path
