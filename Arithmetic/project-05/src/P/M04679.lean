import P.M15099
import P.M19720
import P.M52863
import P.M82604
import P.M98499
import P.M78238
import P.M65421
import P.M07935
import P.M72459
import P.M66548
import P.M89138
import P.M40526

namespace w439130.w276051.w278989

open w351061 w387988 w387988.w703637 NumberField Module

def w676516 : ℕ → ℕ → ℕ := w859866.w451509.w430385 w409989.w451509.w760124

def w784345 (e H n : ℕ) : ℕ := (H + 2) ^ w676516 e n

def w119760 (e H n : ℕ) : ℕ := w784345 e H n + 1

def w044198 (d D : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  w830267 w365714 w602439 fun n => w363232.w636332 d n * D

theorem w298184 (F : Type) [Field F] [NumberField F] :
    w000510 F fun n => w363232.w636332 (finrank ℚ F) n * (discr F).natAbs := by
  intro n x hx0 hx1
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have w463900 : 1 + Real.log |(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith [Real.log_le_sub_one_of_pos hD]
  refine (w363232.w361997 _ n F rfl x hx0 hx1).trans ?_
  rw [Nat.cast_mul]
  gcongr

theorem v532100 : w295008 (w949699 w365714 w602439 w363232.w636332) :=
  w110834 w363232.w361997

theorem w480756 :
    w300303 (w647893 w365714 w602439 w363232.w221412) :=
  w540361 w363232.w882926

theorem w762293 (F : Type) [Field F] [NumberField F] :
    w114378 F (w044198 (finrank ℚ F) (discr F).natAbs) :=
  w249110 F (w298184 F)

theorem w940841 (F : Type) [Field F] [NumberField F] :
    w391458 F (w731081 (w044198 (finrank ℚ F) (discr F).natAbs) (finrank ℚ F)) :=
  w999467 F (w762293 F)

theorem w822795 : w793295 w784345 :=
  fun f hf H n hH a b hab w713276 => by
    rw [w784345, Nat.cast_pow]
    exact w859866.w451509.w372096 _ n f hf rfl (H + 2) (Nat.le_add_left 2 H)
      (fun i => (hH i).trans (Int.ofNat_le.2 (Nat.le_add_right H 2))) a b hab w713276

theorem w415080 : w324264 w119760 :=
  w054829 w822795

theorem w515223 : w437712 w784345 :=
  w771799 w822795

theorem w345509 :
    w775228 (w748883 w784345) :=
  w811036 w515223

theorem w953683 : w491504 (w160819 w784345) :=
  w990413 w515223

theorem w827361 :
    w158640 (w205160 w784345) :=
  w268700 w822795

theorem w273796 : w559396 (w402392 w784345) :=
  w184852 w822795

theorem w765585 :
    w969604 (w424936 w363232.w704592 (w160819 w784345)) :=
  w747160 w363232.w169102 w953683

theorem w270707 {n : ℕ} {l : List ℕ} (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (w728137 : (l.map Nat.factorial).prod = n.factorial) :
    n < w144507 (w784345 2 2 1) (w784345 100 (Nat.factorial 100) 1) :=
  w834590 w515223 hl w728137

theorem w718742 {n d k y l : ℕ} (h : w572863 n d k y l) (w794563 : 5 ≤ k ∨ (k = 4 ∧ 3 ≤ l)) :
    n ≤ w031043 w119760 ∧ d ≤ w031043 w119760 ∧ k ≤ w031043 w119760 ∧
      y ≤ w031043 w119760 ∧ l ≤ w031043 w119760 :=
  w475142 w415080 h w794563

theorem w038823 :
    w773907 (w537312 w784345) :=
  w546107 _ w515223

theorem w983039 :
    w000181 (w146181 w784345) :=
  w853276 _ w515223

theorem w929012 :
    w255155 (w912480 w784345) :=
  w249776 _ w515223

theorem w101978 :
    w595711 fun a => w912480 w784345 a 1 :=
  w154227 _ w515223

end w439130.w276051.w278989
