import P.M29043
import P.M73985

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w448063
open Matrix NormedSpace v747052 w581521.L w581521.w240050.w620167 Module
open W (w039537 w093127 w137743 v699051 w997872 Pair w748115 w213904)
open w926680 (w770535 w704127)
open w926680.A
open w002806 (w595371 w458773 w517429 v642264 w731930 w193770 w757506)

variable {D₀ : w063846} {m₀ : ℕ} (ρ₀ : Fin D₀.n → w427199 m₀ ℚ) (w652736 a₀ : w427199 m₀ ℚ) (z₀ : w427199 m₀ ℝ) (y₀ : w295602 D₀.n ℝ) (t₀ : Fin 2 → w427199 D₀.n ℚ)
  (e₀ : Fin 2 → w427199 m₀ ℚ)
def w929335 (η : ℝ) : Prop := ∀ D ι X t m ρ ψ a z e q, w748115 D₀ D ι X X → w213904 D ι t₀ t → w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e X q →
  w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e X → ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x,
    (∀ i, w926680.w300119 D B (α i) ∧ l i * α i = α i * t i ∧ w062698 ρ ψ a (w093127 (α i)) (e i) (e' i)) →
      w926680.w783655 D (w039537 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem w031890 : w001044 = ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, w929335 ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ η := rfl
theorem w659370 (pos : w184742) {F : ℕ → ℕ} (w779923 : w399838.w265480 F) (eta : w399838.w059462.w584885 F) {R : ℕ} (b : w399838.w524132 R) (sl : w399838.w059462.w812906 R D₀) (w566685 : m₀ ≤ R)
    (ay : w399838.w436018 ℝ R y₀) (al : w399838.w436018 ℝ R (fun i => w093127 (ρ₀ i), w093127 w652736, w093127 a₀, fun i => w093127 (t₀ i), fun i => w093127 (e₀ i)))
    (d : w704127 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀) : 0 < F R ∧ w929335 ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ (F R : ℝ)⁻¹ := by
  have w042989 : 0 < F R := ((ack_pos 6 _).trans_eq (Function.iterate_succ_apply' (ack 6) 8 R).symm).trans_le (w779923.le R)
  obtain ⟨p, mp, p0, pp, hη⟩ := eta D₀ m₀ ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ R b sl w566685 ay al d
  have w459039 : (0 : ℝ) < F R := Nat.cast_pos.2 w042989
  simp only [← le_inv_mul_iff₀ w459039] at hη
  have w512593 := inv_pos.2 w459039
  refine ⟨w042989, ?_⟩
  generalize (F R : ℝ)⁻¹ = η at hη w512593
  clear eta w779923 b sl ay al
  rintro D ι X t m ρ ψ a z e q w910061 ex r ⟨κ, w265582, -⟩ B T α l e' x hα ⟨-, -, h, w005041, w292208⟩
  have q₀ := d.pair.1
  have q₁ := r.pair.1
  have k₀ := pos _ _ _ _ _ _ _ _ _ d
  have gc := fun {x y} => w466787 (κ := κ) (x := x) (y := y) (fun b => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (a := a₀) b.2 (by
    rintro _ (rfl | ⟨j, rfl⟩); exacts [rfl, (q₀.lie j j).2.2])).symm) fun b => (w265582 b).1
  have on : ∀ x, Commute (w093127 a₀) x → ∃ y, (x, y) ∈ w265480 κ := fun x c => by
    obtain ⟨w, u, rfl⟩ := Algebra.adjoin_le (S := (w265480 κ).map (AlgHom.fst ℝ _ _)) (by
      rintro _ ⟨b, u, rfl⟩; exact ⟨_, w349639 κ ⟨b, Algebra.subset_adjoin u⟩, rfl⟩) (w130462 q₀ k₀ d.w051283 c.symm)
    exact ⟨_, u⟩
  have w138154 : ∀ c ∈ Algebra.adjoin ℝ {w093127 a₀}, ∃ c' ∈ Algebra.adjoin ℝ {w093127 a}, (c, c') ∈ w265480 κ := fun c u => by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ _).le u
    exact ⟨_, Algebra.adjoin_le (Set.singleton_subset_iff.2 (w002806.w189860 ((w265582 ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩).2.2.2.2.2 rfl).1))
      (Polynomial.aeval_mem_adjoin_singleton ℝ _), w757506 (w349639 κ ⟨a₀, Algebra.subset_adjoin (.inl rfl)⟩) Q⟩
  have ge : ∀ i, (w093127 (e₀ i), w093127 (e i)) ∈ w265480 κ := fun i => by
    obtain ⟨w, u⟩ := on _ (w986238 q₀ i).symm
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    obtain ⟨b, v, -⟩ := w589430 u φ
    have : b.1 = e₀ i := v.trans (Matrix.ext fun j k => LinearMap.congr_fun hφ (e₀ i j k))
    exact this ▸ (w265582 b).2.2.2.1 i this ▸ w349639 κ b
  have w490911 : ∀ u, (v647467 ρ₀ u, v647467 ρ (w343542 ι *ᵥ u)) ∈ w265480 κ := fun u => by
    rw [show v647467 ρ (w343542 ι *ᵥ u) = _ from w002806.w326904 ρ (w343542 ι) u, v647467, prod_mk_sum]
    exact sum_mem fun j _ => (w265480 κ).smul_mem (x := (_, _)) (by
      have := w349639 κ ⟨ρ₀ j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
      rwa [(w265582 _).2.2.1 j rfl, w894227] at this) _
  obtain ⟨p', w684688, gp⟩ := w138154 p mp
  have w296076 : p' * p' = p' := sub_eq_zero.1 (w964927 (by simpa only [Prod.mk_mul_mk, Prod.mk_sub_mk, pp, sub_self] using sub_mem (mul_mem gp gp) gp))
  obtain ⟨ε, Y, pm, w117776, hY, P0⟩ : ∃ ε Y, v139598 D ε ∧ Y ∈ Algebra.adjoin ℝ {w093127 a} ∧ (∀ u, v647467 ρ (ε *ᵥ u) = Y * v647467 ρ u) ∧ p' * Y ≠ 0 := by
    obtain ⟨n, ε, pm, s1, -⟩ := w686778 D
    obtain ⟨-, -, -, ht⟩ := w002806.hat (R := ℝ) q₁
    choose Y w117776 hY using fun j => ht (ε j) (E.w344946.w327887.2 fun x => ((pm j).1 x).symm)
    by_contra! z
    obtain ⟨B, hB⟩ := w002806.w181772 q₁ r.pair.2.2 r.w051283 r.cut.1.1
    obtain rfl : p' = 0 := w002806.w774360 hB fun u => by
      rw [← one_mulVec u, ← s1, sum_mulVec, map_sum, Finset.mul_sum, zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hY j u, ← mul_assoc, z _ _ (pm j) (w002806.w301901 (w117776 j)) (hY j), zero_mul]
    refine p0 (w044465 fun φ => by_contra fun n => ?_)
    obtain ⟨b, u, v⟩ := w589430 gp φ
    refine r.pair.2.1 ?_
    obtain ⟨b', i⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℚ b)).1 (fun _ _ h => Subtype.ext
      ((u ▸ w397363 q₀.cm.2.2.2.1 (w002806.w025394 φ mp) n).mul_left_cancel (congrArg Subtype.val h))) 1
    rw [← one_mul a, ← map_one κ, ← i, LinearMap.mulLeft_apply, map_mul, v, Matrix.map_zero _ φ.map_zero, zero_mul, zero_mul]
  obtain ⟨s, S⟩ := w404988 w910061 pm
  have w717005 := mul_mem w684688 w117776
  let 𝓡 := w141995 κ (p' * Y) fun w u => (w542506 (gc u).2.symm w717005).symm
  have le : ∀ {w}, w ∈ w265480 κ → w ∈ 𝓡 := fun u => ⟨_, u, rfl⟩
  have r1 : (p, 1) ∈ 𝓡 := ⟨p', gp, by rw [mul_one, mul_assoc, ← w542506 (w542506 rfl w684688).symm w117776, ← mul_assoc, w296076]⟩
  have r2 : ∀ x, (v647467 ρ₀ (s *ᵥ x), v647467 ρ x) ∈ 𝓡 := fun x => ⟨_, w490911 _, by
    rw [mul_assoc, mul_assoc, ← hY, ← hY, mulVec_mulVec, mulVec_mulVec, S.w603763]⟩
  have all := v777704 (D := D) (P := fun g => ∃ g₀ ∈ w997872 D₀, ∃ A₀ A, Lift ρ₀ w652736 a₀ g₀ A₀ ∧ Lift ρ ψ a g A ∧ s * g = g₀ * s ∧
      g₀ * (1 - s * (ε * w343542 ι)) = 1 - s * (ε * w343542 ι) ∧ (A₀, A) ∈ 𝓡 ∧ (A₀⁻¹, A⁻¹) ∈ 𝓡)
    ⟨1, w428869, 1, 1, v653947, v653947, by simp, one_mul _, one_mem _, by rw [inv_one, inv_one]; exact one_mem _⟩
    fun g x ⟨g₀, m₀, A₀, A, u₀, u, a1, a2, a3, w560602⟩ => ⟨_, w745806 (w535715 _) m₀, _, _, v438869 (w029953 q₀ (s *ᵥ x)) u₀, v438869 (w029953 q₁ x) u,
      mul_mem (w193770 (S := w731930 s) (w423467 pm S x)) (show (g₀, g) ∈ w731930 s from a1), by
      have := w193770 (S := w731930 (1 - s * (ε * w343542 ι))) (x := ad D₀.L ℝ (s *ᵥ x)) (y := 0) (show _ = _ by rw [mul_zero, mul_sub, w421714 S, mul_one, sub_self])
      rw [mul_assoc, a2, ← show _ = exp _ * _ from this, exp_zero, mul_one], mul_mem (w193770 (r2 x)) a3, by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.exp_neg, ← Matrix.exp_neg]; exact mul_mem w560602 (w193770 (neg_mem (r2 x)))⟩
  obtain ⟨H, uH⟩ := w141235 q₁ h w005041
  have w894435 := fun i => w745806 (w167517 w005041) (hα i).1.2.1
  choose g₀ m₀ A₀ A u₀ u a1 a2 a3 w560602 using fun i => all _ (w894435 i)
  have rk := hη g₀ A₀ fun i => ⟨m₀ i, u₀ i, fun v => by
    have ce : ∀ {D : w063846} {ω} {t : w427199 D.n ℚ}, w823596 D ω → (∀ ω ∈ w137743 D, ω * t = t * ω) → w093127 t * ω = ω * w093127 t := fun c k =>
      (Submodule.span_le (p := (Subalgebra.centralizer ℝ {w093127 _}).toSubmodule)).2 (by
        rintro _ ⟨ω, u, rfl⟩ _ rfl; exact Commute.map (k ω u).symm w735801) (w765029 c) _ rfl
    rw [v784864 S.w603763 S.w302158 (ce pm.1 (ex i).2) (by
      rw [← Matrix.mul_assoc, ce pm.1 (ex i).2, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (HMul.hMul ε) ((w932100 (t i) ι).symm.trans ((congrArg w343542 (ex i).1).trans (w932100 ι _)))) (ce S.pm.1 (q₀.inv i).2.2.1) (a1 i) (a2 i)
      (v562041 (w894435 i)).1 (v562041 (m₀ i)).2]
    refine w346028 pm S d.cut.w996675.2.2.2 r.cut.2.1 w512593.le (fun v => ?_) v
    rw [← w715945 w005041, mulVec_mulVec, mul_sub, mul_assoc h⁻¹, ← show w093127 (l i) * w093127 (α i) = w093127 (α i) * w093127 (t i) from
      (map_mul w735801 _ _).symm.trans ((congrArg w735801 (hα i).2.1).trans (map_mul w735801 _ _)), Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (w239370 w005041).1.1]
    simpa only [← mul_assoc, (v562041 w005041).1, one_mul, mul_assoc _ (w093127 (α i)), (v562041 (hα i).1.2.1).1, mul_one] using w292208 i v⟩
  clear hη w292208 all ex w910061 w265582
  have w879939 := fun i => (((show Commute _ _ from (u₀ i).2.1).mul_left (w986238 q₀ i)).mul_left (w978337 q₀ (m₀ i) (u₀ i)).2.1).symm
  have w277091 := fun i => mul_mem (mul_mem (a3 i) (le (ge i))) (w560602 i)
  have w239445 : ∀ i, A i * w093127 (e i) * (A i)⁻¹ * H⁻¹ = H⁻¹ * w093127 (e' i) := fun i => by
    obtain ⟨C, w259060, c⟩ := (hα i).2.2
    have v := v438869 (w978337 q₁ (w894435 i) (u i)) (v438869 (w978337 q₁ w005041 uH) w259060)
    rw [(v562041 (w894435 i)).2] at v
    have := w542506 (w986238 q₁ i) (w433392 r.w051283 v.2.1 fun x => by rw [v.2.2, one_mulVec])
    refine (IsUnit.of_mul_eq_one _ (w890894 q₁ w259060).2.1).mul_right_cancel ?_
    simp only [mul_assoc] at this ⊢
    rw [this, c, ← mul_assoc, (w890894 q₁ (u i)).2.1, one_mul]
  obtain ⟨y₁, y₂, f, c₁, c₂, c₃, e₁, k⟩ := w578717 (Q := w093127 w652736 * w961203 ρ₀ z₀ y₀) (a := w093127 a₀) k₀ (by
      rw [← mul_assoc, w161975 q₀, neg_mul, mul_assoc, (w175835 q₀ (.refl _) (w220290 q₀ y₀).symm).eq, mul_assoc])
    ((w397363 q₀.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) d.pair.2).map w735801) (w879939 1) ((w879939 0).mul_right (w542506 rfl mp)) (by
      rw [mul_assoc, ← mul_assoc p, ← w542506 (w879939 0).symm mp, mul_assoc _ p, pp, ← mul_assoc, w797414 q₀ (u₀ 0)]) rk
  obtain ⟨w₁, g₁⟩ := on _ c₁
  obtain ⟨w₂, g₂⟩ := on _ c₂
  obtain ⟨f', g₃⟩ := on _ c₃
  have e₂ := w785253 (y' := 1) (e₁ ▸ add_mem (add_mem (mul_mem (le g₁) (w277091 1)) (mul_mem (le g₂) (sub_mem (one_mem _) (mul_mem (w277091 0) r1)))) (le g₃) :
    (1, w₁ * (A 1 * w093127 (e 1) * (A 1)⁻¹) + w₂ * (1 - A 0 * w093127 (e 0) * (A 0)⁻¹ * 1) + f') ∈ 𝓡) (one_mem 𝓡)
  have w487898 := w890894 q₁ uH
  clear w277091 w879939 rk a1 a2 a3 w560602 u₀ m₀ ge w490911 hα on S pos d k₀ e₁ g₁ g₂ c₁ c₂ c₃ hY r1 gp pm w894435
  rw [w517429 (e' 1) (e' 0)]
  refine Nat.add_le_add_left (v343061 r w717005 P0 (gc g₃).2 uH.2.1 w487898.1 (fun b w246440 => ?_) fun v mv => ?_) _
  · let 𝓜 : Submonoid (w427199 m ℝ) := ⟨⟨{b | ∃ c ∈ Algebra.adjoin ℝ {w093127 a}, ∃ x y, (x, y) ∈ 𝓡 ∧ Commute y (w093127 a) ∧ b = c * y},
      fun ⟨c, u, x, y, v, w, e⟩ ⟨c', u', x', y', v', w', e'⟩ => ⟨_, mul_mem u u', _, _, mul_mem v v', w.mul_left w', by
        rw [e, e', mul_assoc, ← mul_assoc y, w542506 w u', mul_assoc, mul_assoc]; rfl⟩⟩, 1, one_mem _, 1, 1, one_mem _, .one_left _, (one_mul 1).symm⟩
    have : b ∈ (Algebra.adjoin ℝ _).toSubmodule := w130462 q₁ r.pair.2.2 r.w051283 w246440.symm
    rw [Algebra.adjoin_eq_span] at this
    refine (Submodule.span_le (p := ((Algebra.adjoin ℝ {w093127 a}).toSubmodule.map (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f')).comap
      (LinearMap.mulLeft ℝ (p' * Y) ∘ₗ LinearMap.mulRight ℝ f' ∘ₗ LinearMap.mulLeft ℝ f'))).2 (fun b u => ?_) this |>.imp fun _ h => ⟨h.1, h.2.symm⟩
    obtain ⟨c, w871141, x, y, v, -, rfl⟩ := (Submonoid.closure_le (S := 𝓜)).2 (by
      rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩
      exacts [⟨_, Algebra.self_mem_adjoin_singleton _ _, 1, 1, one_mem _, .one_left _, (mul_one _).symm⟩,
        ⟨1, one_mem _, _, _, r2 _, w220290 q₁ _, ((one_mul _).trans (w126567 j)).symm⟩]) u
    obtain ⟨c₀, m₀, e₃⟩ := k x (let ⟨_, w, _⟩ := v; (gc w).1)
    obtain ⟨c', m', w⟩ := w138154 c₀ m₀
    have := w785253 (y' := c' * f') (e₃ ▸ mul_mem (mul_mem (le g₃) v) (le g₃) : (c₀ * f, f' * y * f') ∈ 𝓡) (mul_mem (le w) (le g₃))
    have w593578 := w542506 (w542506 rfl w717005).symm w871141
    refine ⟨c * c', Subalgebra.mul_mem _ w871141 m', show _ * (c * c' * f') = _ * (f' * (c * y) * f') from ?_⟩
    rw [← mul_assoc f', w542506 (gc g₃).2.symm w871141, mul_assoc c, mul_assoc c, mul_assoc c, ← mul_assoc _ c, ← mul_assoc _ c, w593578, mul_assoc c,
      mul_assoc c, this]
  obtain ⟨v0, v1⟩ := (w458773 (w823840 ((map_mul w735801 _ _).trans ((IsUnit.of_mul_eq_one _ w487898.1).mul_left_cancel (by
    rw [← mul_assoc, ← w364151, ← w239445, mul_assoc, ← w239445, ← mul_assoc, w797414 q₁ (u 0)]))))).1 mv
  have ev : ∀ i, (A i * w093127 (e i) * (A i)⁻¹) *ᵥ H⁻¹ *ᵥ w729349 v = H⁻¹ *ᵥ w729349 (e' i *ᵥ v) := fun i => by
    rw [mulVec_mulVec, w239445, ← mulVec_mulVec, ← w506176]; rfl
  have := congrArg (· *ᵥ H⁻¹ *ᵥ w729349 v) e₂
  simp only [mul_one, ← mulVec_mulVec _ (p' * Y), add_mulVec, ← mulVec_mulVec _ w₁, ← mulVec_mulVec _ w₂, sub_mulVec, one_mulVec, ev, v0, v1,
    sub_self, show w729349 (0 : w295602 m ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero, zero_add] at this
  exact (mulVec_mulVec _ _ f').symm.trans this

end w581521.w569026.w448063
