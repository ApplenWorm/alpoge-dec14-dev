import P.M50859
import P.M55103
import P.M58238
import P.M70414
import P.M88120

noncomputable section
namespace w439130.w285463.v296206
open w705092 CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem w465556 {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : w801563 j) : ∃ f, j f = a.1 := by
  have : w801563 j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem w772078 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : v861911.w037467) {C : w285463 F}
include hG

theorem w805581 {y : C.X} {f : C.field} (hf : f ≠ 0) (h : w593040 y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.w878208 F C
  obtain ⟨h1, h2, -⟩ := hG.w018069 F C y _ (he y).1
  exact h2.2 fun ht => hf (w772078 _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem w505549 {y : C.X} {f : C.field} {c : F} (h : w593040 y (f - algebraMap F _ c)) :
    w593040 y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.w878208 F C
  obtain ⟨h1, -⟩ := hG.w018069 F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (w772078 _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem v565515 {x : C.v294081} {j} (hj : w877088 x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').v450328 j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (w801563 j ⧸ J) ∧ 0 < finrank F (w801563 j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, w513829, h0, hr, hd⟩ := hG.w307904 F (Pair.mk C x {z} h h') j hj
  have := w494574.v211053.w598478 hG.cells F _ _ J hA h0
  have w713276 : J ≠ ⊤ := fun ht => by
    have h1 := (w513829 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((w505549 hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 w713276
  have hp : 0 < finrank F (w801563 j ⧸ J) := finrank_pos
  exact ⟨J, w513829, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem w264826 {P : Pair F} {j I} (hj : w877088 P.x j) (hI : P.v450328 j I) {z : P.C.X}
    (hz : z ≠ P.x.v903378) (h : ∀ f (a : w801563 j), j f = a.1 → a ∈ I → w593040 z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.w307904 F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := w465556 j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := w465556 j a
  have hc : IsClosed {z} := w805581 hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, w513829, -, -, hd'⟩ := hG.w307904 F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := w465556 j a
    rw [w513829 f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun w573381 => (hI f a hf).2 fun y hy => w573381 y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := v565515 hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.v838020 = P.C.hom.residueDegree z + P.v838020 := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : w285463 E} {p : C'.X ⟶ P.C.X} {x' : C'.v294081}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (w801563 j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : w877088 x' j'
  ring : w801563 j' = v973109 (w801563 j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  w018069 : ∀ y f, w593040 y (i f) ↔ w593040 (p y) f
  fibre : ∀ y, p y = P.x.v903378 ↔ y = x'.v903378

theorem Lift.v819868 {i j'} (L : Lift p x' j i j') {f} {a : w801563 j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, w396900, h]

section
variable [NumberField F] [NumberField E] (hG : v861911.w037467)
include hG

omit [NumberField E] in
theorem Lift.v674953 {i j'} (L : Lift p x' j i j') (hj : w877088 P.x j) (hI : P.v450328 j I) {w : C'.X}
    (hw : w ≠ x'.v903378) : p w ∈ P.Δ ↔ ∀ f (a : w801563 j), j f = a.1 → a ∈ I → w593040 w (i f) :=
  ⟨fun h f a hf ha => (L.w018069 w f).2 ((hI f a hf).1 ha _ h),
    fun h => w264826 hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.w018069 w f).1 (h f a hf ha)⟩

variable (hE : w931699)
include hE

theorem v768555 (hp : v624124 p) (hx : p x'.v903378 = P.x.v903378) (hj : w877088 P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, w358720, w927078, w882670⟩ := hG.w038380 F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (w358720 a).symm
  obtain ⟨-, e, he⟩ := hG.w878208 E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance w927078 j hj.1
  have h4 : ∀ y, p y = P.x.v903378 → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (w882670 y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (w882670 y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (w705775 _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.v903378).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem w064620 {n : ℕ} (σ : P.v265048 E n) (hj : w877088 P.x j) (hI : P.v450328 j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → w801563 j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, w078688 j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := v768555 hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).v903378 ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have w573381 : ∀ k, w078688 j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), w573381,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := w465556 j a
  exact (w505549 hG (w573381 k _ _ (L.v819868 hf))).1 ((L.w018069 _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem w261441 (hG : v861911.w037467) (hE : w931699) : w665982 := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.w532696 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.w307904 F P j hj
  have hfin := w494574.v211053.w598478 hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, w652736, -, -, w807459, hk₀, -⟩ := w494574.v211053.w503854 F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := w738162.w400494.w753737 F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (w801563 j ⧸ I)) → w801563 j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (v737971 M).comp w807459, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := w465556 j a₀
  have w029106 : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, w573381, hz⟩ := w064620 hG hE σ hj hI
    refine le_antisymm (by simpa using v728609 (I := I) ((w357412 L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = v105279 L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := w246391 hA.2.1 L.ring (ψ k)
      have w513829 : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← w246937, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.w139050 E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => w029106 (by
        have h1 := w513829 a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.v819868 hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := w465556 j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.v674953 hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.v819868 hg)).1 (w513829 a ha) w hw)
        exact (w505549 hG (w573381 l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.w842758 F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).v903378 = P.x.v903378 := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := v768555 hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => w246391 hA.2.1 L.ring (ψ k)
  have w573381 : ∀ k, w078688 j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.v903378 ≠ (e₀ P.x).v903378 := fun k h =>
    (e.symm (χ k)).2 ((hG.w224769 M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).v903378 := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.v674953 hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using w805581 hG ((map_ne_zero i).2 w029106) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).v903378 ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, w513829, -, w495434, w885505, w271607, -⟩ := v565515 hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := w494574.v211053.w503854 M _ J w495434 w885505
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := w856276 (I := I) ((v737971 N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := v105279 L.ring (θ ⟨0, w271607⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := w465556 j a
        exact hθ _ _ ((w513829 _ _ (L.v819868 hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, w271607⟩ = (Algebra.ofId M N).comp (χ k) := w357412 L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (w264826 hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above w513829 (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, w271607⟩ b hb
    rw [h3] at h4
    exact (w505549 hG (w573381 k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.v674953 hG hj hI (hy k)).2 fun f a hf ha => (w505549 hG (w573381 k _ _ (L.v819868 hf))).2 ?_
    rw [← w246937, hχ, hk k a ha]

theorem w401994 : w737058 → v861911.w037467 → v861911.w836271 → w665982 := fun s hG _ =>
  w261441 hG (s.w737089 hG.tow486896 (s.w084465 hG.tow486896))

end w439130.w285463.v296206
