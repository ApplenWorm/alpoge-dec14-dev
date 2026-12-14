import P.M65392
import P.M47711
import P.M64292
import P.M43477
import P.M34168
import P.M10805
import P.M88406
import P.M78236
import P.M41032
import P.M52868
import R.M62918

noncomputable section

open AlgebraicGeometry w439130.V.w052580 w439130.w772194 w439130.w772194.v795747.w403019 IsLocalRing

namespace w439130.w633140

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K} {b : Fin (X.M + 1)}

theorem w362289 : w629893 := by
  intro L K _ _ _ _ Y
  obtain ⟨X₀, f₀, ι₀, w009972, hc₀⟩ := w441560 L K Y
  obtain ⟨t₀, ht₀, w770377⟩ := w796562 v795747.w191258 ⟨ι₀, w009972, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, -, hch₁⟩ := v795747.w021059 w237359 L K Y X₀ f₀ w009972 t₀ ⟨ι₀, hc₀⟩ ht₀
  exact ⟨Y₁, fun b => w728849 hc₁ w770377 b, hch₁⟩

theorem w835645 (q : PrimeSpectrum (X.w667821 b)) (t : Localization.AtPrime q.asIdeal) :
    w087923 (X.w667821 b) q t ∈ v692533 X b q ↔ t ∈ maximalIdeal (Localization.AtPrime q.asIdeal) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (w087923 (X.w667821 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, w870026, w870026] at h
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff _ q.asIdeal]
  refine ⟨fun ⟨s', a', hs', ha', h'⟩ => ?_, fun ha => ⟨s, a, s.2, ha, h⟩⟩
  have e : s' * a = s * a' := Subtype.ext (by push_cast; rw [← h, ← h']; ring)
  exact (q.isPrime.mem_or_mem (e ▸ q.asIdeal.mul_mem_left _ ha')).resolve_left hs'

theorem w953697 (q : PrimeSpectrum (X.w667821 b)) : Function.Injective (w087923 (X.w667821 b) q) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.asIdeal.primeCompl t
  have h := congrArg (w087923 (X.w667821 b) q) (IsLocalization.mk'_spec' (Localization.AtPrime q.asIdeal) a s)
  rw [map_mul, ht, mul_zero, w870026] at h
  rw [show a = 0 from Subtype.ext h.symm]
  exact IsLocalization.mk'_zero _

theorem w490581 (q : PrimeSpectrum (X.w667821 b)) {n : ℕ} (z : Fin n → Localization.AtPrime q.asIdeal) :
    v814383 (X.w461946 b q) (fun i => w087923 (X.w667821 b) q (z i)) = v692533 X b q ↔
      Ideal.span (Set.range z) = maximalIdeal (Localization.AtPrime q.asIdeal) := by
  have key : ∀ t, w087923 (X.w667821 b) q t ∈ v814383 (X.w461946 b q) (fun i => w087923 (X.w667821 b) q (z i)) ↔
      t ∈ Ideal.span (Set.range z) := fun t => by
    rw [Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc, h⟩
      choose c' hc' using fun i => (w973230 X b q _).1 (hc i)
      exact ⟨c', w953697 q (by simp [h, hc'])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨fun i => w087923 _ q (c i), fun i => (w973230 X b q _).2 ⟨_, rfl⟩, by simp⟩
  constructor
  · intro h
    ext t
    rw [← key, h, w835645]
  · intro h
    ext w
    constructor
    · rintro ⟨c, hc, hw⟩
      have hR : w ∈ v807956 q := hw ▸ sum_mem fun i _ => (v807956 q).mul_mem (hc i) ((w973230 X b q _).2 ⟨_, rfl⟩)
      obtain ⟨t, rfl⟩ := (w973230 X b q _).1 hR
      rw [w835645, ← h, ← key]
      exact ⟨c, hc, hw⟩
    · intro hw
      obtain ⟨t, rfl⟩ := (w973230 X b q _).1 (w330633 q hw)
      rwa [key, h, ← w835645]

theorem w952156 : w925924 := by
  intro L K _ _ _ _ X n b q hn hX hq
  have := hX b
  have := w042924 X b
  have : IsNoetherianRing (X.w667821 b) := Algebra.FiniteType.isNoetherianRing L _
  obtain ⟨s, hs, w477261⟩ := (IsNoetherian.noetherian
    (maximalIdeal (Localization.AtPrime q.asIdeal))).exists_span_finset_card_eq_spanFinrank
  rw [v551210 X hn b q hq] at hs
  refine ⟨_, (w490581 q fun i => ((s.equivFinOfCardEq hs).symm i : Localization.AtPrime q.asIdeal)).2 ?_⟩
  rw [← w477261]
  congr 1
  exact (Set.range_comp Subtype.val _).trans (by simp)

theorem w285902 : w363542 := by
  intro L K _ _ _ _ X n b q z hq hz w hw
  choose z' hz' using fun i => (w973230 X b q _).1 (w330633 q (hz ▸ w604169 q z i))
  obtain rfl : (fun i => w087923 (X.w667821 b) q (z' i)) = z := funext hz'
  obtain ⟨t, rfl⟩ := (w973230 X b q _).1 hw
  obtain ⟨c, hc⟩ := w960344 X b q hq z' ((w490581 q z').1 hz) t
  exact ⟨_, fun i => (w973230 X b q _).2 ⟨c i, rfl⟩, hc⟩

theorem w330323 : w683542 := by
  intro L K _ _ _ _ X n hn hX b
  refine ⟨(Subalgebra.fg_iff_finiteType _).2 (w042924 X b), w997823 X b, fun q => ?_, fun q => ?_⟩
  · have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap L (X.w667821 b)))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (hX b))
    have := w947660.w398629
      (Spec.map (CommRingCat.ofHom (algebraMap L (X.w667821 b)))) (show Spec (CommRingCat.of (X.w667821 b)) from q)
    exact IsRegularLocalRing.of_ringEquiv (R := (Spec (CommRingCat.of (X.w667821 b))).presheaf.stalk q)
      (StructureSheaf.stalkIso (X.w667821 b) q).toRingEquiv.symm
  · obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    have hle : X.w461946 b ⟨m, hm.isPrime⟩ ⊆ v807956 q := w727194 hqm
    obtain ⟨z, hz⟩ := w952156 L K X n b ⟨m, hm.isPrime⟩ hn hX hm
    have hD := w285902 L K X n b _ z hm hz
    refine ⟨z, fun i => hle (w330633 _ (hz ▸ w604169 _ z i)), ?_⟩
    rintro w ⟨s, hs, ha⟩
    obtain ⟨c, hc, hca⟩ := hD _ (w784135 _ ha)
    obtain ⟨c', hc', hcs⟩ := hD _ (w784135 _ s.2)
    refine ⟨fun i => (s : K)⁻¹ * (c i - w * c' i), fun i => (v807956 q).mul_mem (w085385 hs)
      ((v807956 q).sub_mem (hle (hc i)) ((v807956 q).mul_mem ⟨s, hs, ha⟩ (hle (hc' i)))), ?_⟩
    have hL := (KaehlerDifferential.D L K).leibniz (s : K) w
    rw [hca, hcs] at hL
    have : KaehlerDifferential.D L K w = (s : K)⁻¹ • ((s : K) • KaehlerDifferential.D L K w) := by
      rw [smul_smul, inv_mul_cancel₀ (w475423 hs), one_smul]
    rw [this, eq_sub_of_add_eq hL.symm, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← sub_smul, smul_smul]

theorem w505422 : w771794 where
  w164342 := w362289
  w715147 := w330323
  parameters := w952156
  generate := w285902
  w410771 := w106373
  w073519 := w058681 w404966
  w526540 := fun L K _ _ _ _ X Δ =>
    w733592.w328344 w733592.v673066 w733592.w928879 L K X Δ.v684650
  differentials := fun L K _ _ _ _ p => ⟨w733592.w259096.w183720, fun _ hτ =>
    ⟨w733592.w214604.w097525 hτ, w733592.w214604.w401239 hτ⟩,
      (w733592.w928879 L K p).2⟩

end w439130.w633140
