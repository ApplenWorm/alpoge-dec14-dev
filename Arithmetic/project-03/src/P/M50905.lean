module
public import P.M26103

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open v160468 Matrix

namespace w816889

variable {k E : Type} [Field k] {𝒮 : w192698 k}

theorem w627632 (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : v827334 𝒮 T) (η : E → Fin 𝒮.dim → M.w270233) : ∃ P₀ P, w051511 M p η P₀ P := by
  obtain ⟨_, δ, w287526, ϖ, hδ, hϖ, -⟩ := w899770 w279886 w102153 w195353 p k 𝒮 T M
  exact ⟨fun l f e => w158790 M p l (η e) (w287526 f), fun l f e i => w158790 M p l (η e) (ϖ f i), δ, w287526, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem w915363 (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : v827334 𝒮 T) (f : 𝒮.Frame) (w513829 : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, w221475 p M.w335355.base 1 δ → M.w335355.w026080 p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.w335355.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := w899770 w279886 w102153 w195353 p k 𝒮 T M
  obtain ⟨hb, w998640, hbf, hpf, -⟩ := w102153 p M.w270233 T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.w270233 (𝒮.frame f i)) _ (M.w802952 f) M.w335355.base δ hδ
  obtain ⟨J, hJ'⟩ := w513829
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.w335355.base (algebraMap 𝒮.Base M.w270233 (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.w698718, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have w158953 := hb.v305283 ι
  rw [hι] at w158953
  obtain ⟨w287526, w031836⟩ := w195353 p _ _ _ _ _ _ _ _ M.w335355 1 _ w158953
  have h₀ := h _ w287526 w158953 w031836
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have w560890 := (hb.add (w998640 j)).v305283 ι
  rw [add_zero, hι] at w560890
  obtain ⟨ϖ, hϖ⟩ := w195353 p _ _ _ _ _ _ _ _ M.w335355 1 _ w560890
  have hj := h _ ϖ w560890 hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end w816889

open w816889 in
public theorem w383004 : w816889 := by
  intro w573381 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, w116216 η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨w706466, w743646, hg⟩ := w627632 p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ w053249 w563048, w051511 (𝒜.loc a) p (η.loc a).η w053249 w563048 := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).w830426.domain_nontrivial
    w627632 p (𝒜.loc a) (η.loc a).η
  choose w053249 w563048 ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).w830426 (w053249 a l f e) = w706466 l f e ∧
      ∀ i, (𝒜.res a).w830426 (w563048 a l f e i) = w743646 l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.w335355.base.comp (𝒜.res a).onBase = (𝒜.res a).w830426.comp (𝒜.loc a).w335355.base :=
      RingHom.ext (𝒜.res a).tow374186.w159740
    have hc := w915363 p 𝒜.gen f (𝒜.w920673 f)
      ((𝒜.res a).w830426 (w053249 a l f e) - w706466 l f e) (fun i => (𝒜.res a).w830426 (w563048 a l f e i) - w743646 l f e i)
      fun δ w778160 hδ w010919 => by
        have h₁ := w573381 p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).tow556910 (η.loc a).η η.gen.η 1 1 1
          (w053249 a) (w563048 a) (fun b => δ ((𝒜.res a).onBase b)) w778160 (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (w010919.v663963 (𝒜.res a).tow374186) l f e
        have h₂ := w573381 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (w194980.w556910.v419109 _) η.gen.η η.gen.η 1 1 1 w706466 w743646 δ w778160 hg
          ⟨fun j => by simp [w194980.w556910.v419109], fun l ω => by rw [w194980.w556910.w786458]; simp [w194980.w556910.v419109]⟩
          (fun e => by simp [w194980.w556910.v419109]) hδ w010919.v419109 l f e
        simp only [(𝒜.res a).w177226, (𝒜.res a).w640002, one_pow, one_mul] at h₁
        simp only [w194980.w556910.v419109, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ w686030 using fun l f e => 𝒜.w638511 (w706466 l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.w638511 (w743646 l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [w686030, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = w053249 a l f e := fun l f e =>
      (𝒜.res a).w968637 (by rw [(𝒜.res a).w640002, w686030, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = w563048 a l f e i := fun l f e i =>
      (𝒜.res a).w968637 (by rw [(𝒜.res a).w640002, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end w439130.w611278.w960669
