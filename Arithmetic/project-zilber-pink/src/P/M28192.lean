import P.M56834
import P.M46554
import P.M40130
import P.M28939

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace w228282.B.v479324
theorem w601882 (X : v479324) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (w467740 (g + r)),
    G.card ≤ (Fintype.card (w529675 g M)).factorial * (4 * M) ^ Fintype.card (w247873 g r M) ∧
      ∀ γ, w419489 γ → ∃ γ' ∈ G, w419489 γ' ∧ γ'⁻¹ * γ ∈ w457624 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : w467740 (g + r) // w419489 γ} := ⟨⟨1, X.w893815⟩⟩
  choose π n H using fun γ : {γ : w467740 (g + r) // w419489 γ} => X.w536674 (M := M) hM h2 γ.2
  let d : {γ : w467740 (g + r) // w419489 γ} → (w529675 g M ≃ w529675 g M) × (w247873 g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := w247873 g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.w208700 γ'.2
  refine ⟨γ'.2, (X.w400932 _).2 ⟨X.w698765 hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, w410163⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.w626171 hM h2 hi (X.w893910 γ'.2 hT) (X.w893910 h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← w158689 q, ← w958366]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, w410163 (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.w963817 hi γ'.2 hT, inv_mul_cancel, X.v834731, ← X.w963817 hi h hT] at this

open MvPolynomial in
theorem w400668 (X : v479324) (hM : 0 < M) (h2 : 2 ∣ M) {γ : w467740 (g + r)} (h : w419489 γ) {n : ℕ} {P : MvPolynomial (w247873 g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (w247873 g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ w982834 g r, eval (co M T) P' = 0 ↔ eval (co M (v089970 γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.w536674 hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [w979088]
  refine (w858241 (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end w228282.B.v479324

namespace w228282.w556393
theorem w709523 (w079641 : v972529) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w057762 : N.w679189) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    ∃ δ : w467740 (g + r), w419489 δ ∧ w056784.w334230 (v089970 δ.1 T) := by
  obtain ⟨γ, hc⟩ := (w057762 g).1 (v918804 T) hT.2
  obtain ⟨a1, a2, -, w321856, cs, -⟩ := w894543 g r
  obtain ⟨b, hb⟩ : ∃ b : w772616 g r ℤ, ∀ i j, |(toR (v886128 γ.1) * w340883 T + w343542 (w973183 ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (v886128 γ.1) * w340883 T) i j), fun i j => by
      simpa [w343542, sub_eq_add_neg] using abs_sub_round ((toR (v886128 γ.1) * w340883 T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (w066881 g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((w573579 (w343542 (w973183 ℚ b)) (toR (v886128 γ.1) * w340883 T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((w079641 g).2.1 γ).1
  have w419095 : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((w066881 g r).1 ℚ).1 _).1 ((w066881 g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (w001122 ..).symm.trans
      ((congrFun (congrFun (congrArg (w835325 ℚ) e') i) j).trans (w001122 ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (w001122 ..).symm.trans
      ((congrFun (congrFun (congrArg (w785456 ℚ) e') i) j).trans (w001122 ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (v918804 T) hT.2 (w340883 T) (w833695 T) (a1 T hT).2.1).2.2.2.2 _ hγ (w973183 ℚ b) s w419095
  rw [show v749107 _ _ _ = T from (a1 T hT).1, ← e, ← (w079641 _).1, ← (w079641 _).1] at h4
  obtain ⟨w456038, w475049, w303567, w824431, -⟩ := a2 _ hc.1 (toR (v886128 γ.1) * w340883 T + w343542 (w973183 ℚ b)) _ ((a1 T hT).2.1.add (((w419095.map Rat.cast).add
    ((w573579 (w343542 (w973183 ℚ b)) (toR (v886128 γ.1) * w340883 T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨w456038, w475049.symm ▸ hc, w303567.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun w824431 i) j)).trans
    ((add_assoc (w833695 T i j).re (w343542 s i j) _).symm.trans (add_right_comm _ _ _))
end w228282.w556393

namespace w228282.C
theorem w335968 {𝔲 : Sub r} (w419095 : ∀ S ∈ 𝔲, S.IsSymm) (c : w570889 r → w529675 g M) : ∃ Z : w380327 g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ w982834 g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.v129527 := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : w570889 r => (LinearMap.proj o ∘ₗ w907439 r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → w570889 r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => w238144 (w419095 _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (w794473.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [w598381, w598381, w452299, w452299, show w729349 S none = 0 by simp [w729349, v821038, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (w096916 _ _ _).trans_ne (pow_ne_zero _ (h _))
end w228282.C
