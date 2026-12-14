import P.M46383
import P.M91107
import P.M84460
import P.M17773

namespace w595962.w325710

open Finset Matrix w242173.K w439130.w611278 MvPolynomial w277889

variable {R S : Type} [CommRing R] [DecidableEq R] [CommRing S] [DecidableEq S] {g M : ℕ} {ζ : R}
  {y : w529675 (Fin g) M → R}

theorem w388594 {φ : R →+* S} (h : Function.Injective φ) : w313030 (φ ζ) (φ ∘ y) ↔ w313030 ζ y := by
  have h₁ : ∀ j, φ ζ ^ j = 1 ↔ ζ ^ j = 1 := fun j => by rw [← map_pow, map_eq_one_iff φ h]
  refine and_congr (by simp only [ne_eq, h₁]) (and_congr (by simp only [Function.comp, map_ne_zero_iff φ h]) ?_)
  rw [← w399833 h (w098999 ζ), ← w399833 h fun o : Option _ => o.elim _ (w098999 ζ)]
  refine Eq.congr (congrArg _ (funext fun o => funext fun μ => ?_)) (by simp only [w746977])
  cases o <;> simp [w746977]

theorem w313030.w565431 (h : w313030 ζ y) (hM : M ≠ 0) : IsPrimitiveRoot ζ (2 * M ^ 2) := by
  exact .mk_of_lt ζ (by positivity) h.1.1 fun j h₀ hj => h.1.2 j (mem_Ioo.2 ⟨h₀, hj⟩)

private theorem w732861 (hM : M ≠ 0) (h₄ : 4 ∣ M) (b : w529675 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    v341837 (M / 2) (w561525.up b) ((M / 4) • l) ↔ v154270 2 (v749107 b) (v422919 4 l) := by
  obtain ⟨m, rfl⟩ := h₄
  have m₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  have key (u : ℕ) (v k : ℤ) : (u : ℝ) / (4 * m : ℕ) - ((4 : ℕ) : ℝ)⁻¹ * v = ((2 : ℕ) : ℝ)⁻¹ * k ↔
      (u : ℤ) - m * v = (2 * m : ℕ) * k := by
    rw [← Int.cast_inj (α := ℝ)]
    push_cast
    field_simp
    constructor <;> intro h <;> linarith
  rw [show 4 * m / 2 = 2 * m by omega, show 4 * m / 4 = m by omega]
  simp only [v341837, v154270, v422919, v749107, w502884, w561525.up, Prod.ext_iff, funext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, key, forall_and]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨k, h, h'⟩ => ⟨fun i => ⟨_, h i⟩, fun i => ⟨_, h' i⟩⟩⟩
  choose k hk using h
  choose k' hk' using h'
  exact ⟨(k, k'), hk, hk'⟩

theorem w607943 (hM : M ≠ 0) (h₄ : 4 ∣ M) (p : w529675 (Fin g) M → Prop) :
    (∀ a : w529675 (Fin g) 4, ∃ b, v341837 (M / 2) (w561525.up b) ((M / 4) • w561525.up a) ∧ p b) ↔ ∃ χ, w134742 χ ∧ ∀ c, p (χ c) := by
  simp only [w732861 hM h₄]
  refine ⟨fun h => ?_, fun ⟨χ, hχ, hp⟩ a => (hχ _ (w109969.2 ⟨_, rfl⟩)).elim fun c hc => ⟨_, hc, hp c⟩⟩
  choose χ h₁ h₂ using fun c : w529675 (Fin g) 2 => h (fun i => (c.1 i).castLE (by norm_num), fun i => (c.2 i).castLE (by norm_num))
  refine ⟨χ, fun q hq => ?_, h₂⟩
  obtain ⟨l, rfl⟩ := w109969.1 hq
  have lt (x : ℤ) : (x % 2).toNat < 2 := by omega
  refine ⟨(fun i => ⟨_, lt (l.1 i)⟩, fun i => ⟨_, lt (l.2 i)⟩), (h₁ _).trans
    (v154270.symm ⟨(fun i => l.1 i / 2, fun i => l.2 i / 2), ?_⟩)⟩
  have key (x : ℤ) : ((4 : ℕ) : ℝ)⁻¹ * x - ((4 : ℕ) : ℝ)⁻¹ * (((x % 2).toNat : ℤ) : ℝ) = ((2 : ℕ) : ℝ)⁻¹ * (x / 2 : ℤ) := by
    have := congrArg (Int.cast : ℤ → ℝ) (show x = (x % 2).toNat + 2 * (x / 2) by omega)
    push_cast at this ⊢
    linarith
  exact Prod.ext (funext fun i => key _) (funext fun i => key _)

theorem w061635 (hM : M ≠ 0) {G : MvPolynomial (w935068 g M) ℂ}
    (h : ∀ q ∈ w845944 g M, eval q G = 0) : aeval (w270997 M (ex (2 / M ^ 2))) G = 0 := by
  have one : w421579 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨isSymm_one.smul _, by
    convert PosDef.one (n := Fin g) (R := ℝ) using 1
    ext i j
    by_cases e : i = j <;> simp [one_apply, e]⟩
  obtain ⟨ξ, hξ⟩ := w615091 hM one.1
  refine w935909.v500185 (H := {ξ | w421579 (v348260 M ξ)}) (fun η hη => ?_) w187598
    ⟨ξ, show w421579 (v348260 M ξ) from hξ.symm ▸ one⟩ fun η hη t => w048728 hη (by simp)
  convert w935909.aeval (w398678 hM) G η hη using 1
  exact (h _ ⟨_, hη, 1, one_ne_zero, (one_smul _ _).symm⟩).symm

private theorem w232829 (b : w529675 (Fin g) M) :
    w855666 b = ex (1 / M ^ 2) ^ ∑ i, (b.1 i : ℕ) * (b.2 i : ℕ) := by
  rw [w855666, ex, ex, ← Complex.exp_nat_mul, mul_left_comm, dotProduct, Nat.cast_sum, Finset.sum_mul]
  refine congrArg (fun s => Complex.exp (_ * s)) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [w040329, v749107]
  push_cast
  ring

private theorem w291694 (hM : M ≠ 0) : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [ex]
  push_cast
  ring_nf

private theorem w553733 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) {D : ℕ} (c : (Fin D → w529675 (Fin g) M) → ℂ) :
    (∀ q ∈ w845944 g M, eval q (∑ μ, C (c μ) * ∏ j, X (μ j)) = 0) ↔
      ∀ d, c ⬝ᵥ w098999 (t := w090824 g M ^ 3 * D) (ex (1 / M ^ 2)) d = 0 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have sq : ex (1 / M ^ 2) ^ 2 = ex (2 / M ^ 2) := by rw [sq, ← w561525.w958366, ← add_div, one_add_one_eq_two]
  have coeff : ∀ (d) (n : Sym2 (Fin g) →₀ ℕ), (∀ i j, n s(i, j) = d i j) →
      c ⬝ᵥ w098999 (t := w090824 g M ^ 3 * D) (ex (1 / M ^ 2)) d = MvPowerSeries.coeff n
        (aeval (w270997 M (ex (2 / M ^ 2))) (∑ μ, C (c μ) * ∏ j, X (μ j) : MvPolynomial _ ℂ)) := fun d n h => by
    simp only [dotProduct, map_sum, map_mul, map_prod, aeval_C, aeval_X, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.coeff_C_mul, w987101 _ hM (w291694 hM).pow_eq_one h, sq,
      Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h d => ?_, fun h => (w768852 g M hL h₄ D _ ?_).2 fun n hn => ?_⟩
  · by_cases hd : ∀ i j, d i j = d j i
    · rw [coeff d (Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => d i j, fun i j => congrArg _ (hd i j)⟩))
        fun _ _ => rfl, w061635 hM h, map_zero]
    · obtain ⟨i, j, hd⟩ := by simpa only [not_forall] using hd
      simp only [dotProduct, w787474 _ hd, mul_zero, sum_const_zero]
  · exact IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
  · rw [← coeff (fun i j => ⟨n s(i, j), Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans hn)⟩) n fun _ _ => rfl, h]

theorem w458158 (hL : w493923 g ≤ M) (h₄ : 4 ∣ M) {e : R →+* ℂ} (he : Function.Injective e)
    (hζ : e ζ = ex (1 / M ^ 2)) : w313030 ζ y ↔ ∃ Ω, w421579 Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ w071700 M Ω = κ • (e ∘ y) := by
  classical
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold w493923; positivity) hL).ne'
  have prim := w291694 hM
  have ne (b : w529675 (Fin g) M) : w855666 b ≠ 0 := w561525.w714227 _
  have cone : (∃ Ω, w421579 Ω ∧ ∃ κ : ℂ, κ ≠ 0 ∧ w071700 M Ω = κ • (e ∘ y)) ↔
      (fun b => w855666 b * e (y b)) ∈ w845944 g M := by
    refine exists_congr fun Ω => and_congr_right fun h => ⟨fun ⟨κ, w568087, k⟩ => ⟨κ⁻¹, inv_ne_zero w568087, funext fun b => ?_⟩,
      fun ⟨κ, w568087, k⟩ => ⟨κ⁻¹, inv_ne_zero w568087, funext fun b => mul_left_cancel₀ (ne b) ?_⟩⟩
    · rw [Pi.smul_apply, w360781 h.1, show w385834 Ω (v749107 b) = κ * e (y b) from congrFun k b,
        smul_eq_mul, mul_left_comm, inv_mul_cancel_left₀ w568087]
    · rw [w071700, ← w360781 h.1, Pi.smul_apply, smul_eq_mul, mul_left_comm, Function.comp,
        congrFun k b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ w568087]
  rw [cone, w744081 g M hL h₄, ← w388594 he, hζ, w313030, w607943 hM h₄, w593635,
    w406136, and_iff_right ⟨prim.pow_eq_one, fun j hj =>
      prim.pow_ne_one_of_pos_of_lt (mem_Ioo.1 hj).1.ne' (mem_Ioo.1 hj).2⟩]
  refine and_congr (by simp [ne]) ⟨fun h G hG rel => ?_, fun h c hc => ?_⟩
  · obtain ⟨c, rfl⟩ := v834990.w354140 _ G hG
    simpa [dotProduct, w232829] using h c ((w553733 hL h₄ c).1 rel)
  · simpa [dotProduct, w232829] using h _ (IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _)
      ((w553733 hL h₄ c).2 hc)

end w595962.w325710
