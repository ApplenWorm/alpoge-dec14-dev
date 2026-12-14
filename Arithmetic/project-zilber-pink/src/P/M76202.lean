import P.M96084
import P.M93997

set_option autoImplicit false

noncomputable section
namespace w810138.N
open w810138.w052580 w439130.w611278 Matrix Complex

section
open w595962 NumberField Module

def w421336 (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  w493923 g * (v838020 G (w748248 g (w493923 g)) g (w493923 g)).factorial
def v160903 (G : ℕ → ℕ) (g : ℕ) : ℕ := w974679.bound G (size (w748248 g (w493923 g)) g (w493923 g))
def w623747 (G : ℕ → ℕ) (g : ℕ) : ℕ := ∑ n ∈ Finset.range (v160903 G g), G n + 1
def w494734 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  v160903 G g * (w277889.w023460 (w211005 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (v160903 G g), G n

theorem w867942 (G : ℕ → ℕ) (g : ℕ) : 0 < w421336 G g := by unfold w421336 w493923; positivity

theorem w156738 {G : ℕ → ℕ} (h : w313156.w299671 G fun n d => G n * d ^ (G n + 1)) (g M : ℕ) (M0 : M ≠ 0)
    (hM : w421336 G g ∣ M) : w202749 g M fun d => w494734 G g M * d ^ w623747 G g := by
  have w314287 : w493923 g ≠ 0 := by unfold w493923; positivity
  have w677466 : 4 ∣ w493923 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have k := w369916 h w602587 w692273 w111656
    (w375055 w602587 w692273 w111656) (even_iff_two_dvd.2 (dvd_trans (by norm_num) w677466))
    ((w561484 g).w751606 w814561 w503005 w314287) M0 hM
    ((w561484 g).w973394 w814561 w503005 w359012 w412323 w048753 (by positivity) M0 w677466
      ((dvd_mul_right _ _).trans hM))
  refine fun L _ _ z => (k L z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))
  beta_reduce
  rw [w494734, w623747, ← v160903, add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

end

theorem w339084 {w499190 B' : ℕ → ℕ} {A' : ℕ → ℕ → ℕ} (h0 : ∀ g, 0 < w499190 g)
    (h : ∀ g M, M ≠ 0 → w499190 g ∣ M → w595962.w202749 g M fun d => A' g M * d ^ B' g) : w736369 w499190 A' B' := by
  refine fun g => ⟨h0 g, fun M hM hd τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := h g M hM.ne' hd
  choose n hn using fun i => w252177 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← w228187]
    refine Eq.trans ?_ (w158689 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (v157470.symm c) / ζ ^ n (v157470.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, w242173.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, w814753 M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := v157470.surjective c
      have h1 : algebraMap k ℂ (y i) = w814753 M τ i / w814753 M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := w714227 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : w935068 g M => y (v157470.symm c) / ζ ^ n (v157470.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (v157470 (g := g) (M := M)).symm y]
    refine w595962.w637250 fun v c => ?_
    have w573381 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, w573381, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

theorem w634747 : w736369 (w421336 w606751.size) (w494734 w606751.size) (w623747 w606751.size) :=
  w339084 (w867942 _) (w156738 w606751.w220417)

end w810138.N
