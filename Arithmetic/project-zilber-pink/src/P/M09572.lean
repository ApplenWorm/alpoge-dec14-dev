import P.M51744
import P.M17577
import P.M17392

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module w581521.w234091 w581521.w209888.R
open W (w748115 w039537 v699051)
variable {l : ℕ} [Fact l.Prime] {S : w911996} {D D₁ : w063846} {k : w870640} {y : w295602 D.n ℝ} {U : w508236 D.n} {C : D.v410370}
variable (l C k y) in
def w265582 : w579530 D.n (w564480 l) := Submodule.span (w564480 l) ((algebraMap ℚ_[l] (w564480 l) ∘ ·) '' (v056009 l C k y : Set _))
theorem w437364 {a} (h : a ∈ v056009 l C k y) : w075445 l ∘ a ∈ w265582 l k y C := Submodule.subset_span ⟨a, h, rfl⟩
theorem w837141 {g : w427199 D.n ℚ_[l]} (h : ∀ a ∈ v056009 l C k y, g *ᵥ a ∈ v056009 l C k y) : ∀ v ∈ w265582 l k y C, g.map (w075445 l) *ᵥ v ∈ w265582 l k y C :=
  (Submodule.span_le (p := (w265582 l k y C).comap (g.map (w075445 l)).mulVecLin)).2 fun _ ⟨a, u, e⟩ =>
    Submodule.subset_span ⟨_, h a u, e ▸ w101144 (w075445 l) g a⟩
theorem w479939 {X} (c : X ∈ v325187 D.L (w564480 l)) : ∀ v ∈ w265582 l k y C, X *ᵥ v ∈ w265582 l k y C :=
  w224272 (fun ω w => w263182 (w075445 l) ω ▸ w837141 (w233919 (w327887.1 w))) c
theorem w856952 (w317680 : w001289) : w265582 l k y C ≤ w831843 D.L (w265582 l k y C) := Submodule.span_le.2 fun _ ⟨a, u, e⟩ => E7.w842896.2 fun v w => by
  have := w837141 (E7.w842896.1 (v534860 w317680 u)) v w
  rwa [w600122, show w075445 l ∘ a = _ from e] at this
theorem w466517 (w797567 : w058947) (w460362 : w416405 S) (w996693 : Top.w488272 D U) (cr : w926680.v782114 D) (mt : D.v804134 y = U) (w544947 : w988684 D y U) (w919495 : (S.C D).w231743 k y)
    (w597550 : ¬ ∃ g m, Nonempty (w174642.v748001 D.L D.y₀ g m)) (a) : a ∈ v056009 l (S.C D) k y :=
  w638625 (B := w564480 l) ((w151589 D.mem (V := w265582 l k y (S.C D)) fun ε c i d x => w585913 (fun _ u => w479939 c _ (w437364 u))
    (((w460362 D U y k l ε w996693 cr mt w544947 w919495 ⟨i, w327887.1 c, d⟩).resolve_right fun ⟨w206272, a, h, w643958, _, _, a0, ht, hl, w951349⟩ => w951349 (w797567 D l ε w206272 a
      (w585913 (fun _ _ => LinearMap.mem_range_self ε.mulVecLin _) a0) h w643958 y w919495.1 (w876037 cr) w597550 ⟨i, w327887.1 c, d⟩ hl ht)).ge
        ⟨x, rfl⟩)).ge trivial)
omit [Fact l.Prime] in
theorem w978337 {α : w271790 D₁ D} (h : ∀ a, α *ᵥ a = 0 → a = 0) (K : Type) [Field K] [CharZero K] : ∃ ψ : w892880 D₁.n D.n K, ψ * w246276 K α = 1 := by
  obtain ⟨f, e⟩ := α.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  refine ⟨w246276 K (LinearMap.toMatrix' f), (w675402 _ _).symm.trans ((congrArg _ (ext_iff_mulVec.2 fun a => ?_)).trans w568596)⟩
  rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
  exact LinearMap.congr_fun e a
theorem w928543 (on : w174642.w242089) (w338389 : w365847) (w748634 : w276988) (w797567 : w058947) (w460362 : w416405 S) (w409519 : w209888.w009005) (hm : w678753 S) (w553964 : w938007) (w942729 : v699051 D)
    (t : D.v970510 ⊤ y) (mt : D.v804134 y = ⊤) (w919495 : (S.C D).w231743 k y) (w131407 : ¬ w413510 D ⊤ y) (a) : a ∈ v056009 l (S.C D) k y := by
  obtain ⟨D₂, ι, X, w996693, cr, w910061⟩ := w409519 D w942729 fun ⟨_, _, ⟨c⟩⟩ => w131407 (w970353 on c w919495.1)
  have hι : D.Hom D₂ ι := ⟨w910061.2.2.1, w910061.2.2.2.1⟩
  have w168457 : Top.U.w949582 D.L D₂.L ι := hι.1
  have inj : ∀ a, ι *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rwa [show finrank ℚ (LinearMap.range ι.mulVecLin) = _ from w910061.2.1, finrank_fin_fun, add_eq_left] at this))
  obtain ⟨η, hη⟩ := w302272 w919495
  obtain ⟨k', w456038, -, w399631, -⟩ := (hm D D₂ ι hι).choose_spec y k η w919495 hη
  have w674330 := E7.w445133 w919495 w456038 w399631.2.1
  have w066881 : D₂.v804134 (w039537 ι y) = LinearMap.range ι.mulVecLin := le_antisymm (w731507 ⟨w399631.1, w996693.1.1, by
    rw [← Submodule.map_top, w211200]; exact ⟨y, w889875, rfl⟩⟩) (by rw [← Submodule.map_top, ← mt]; exact w946055 hι w919495.1)
  have w544947 : w988684 D₂ (w039537 ι y) (LinearMap.range ι.mulVecLin) := by
    refine ⟨⟨Submodule.map_top ι.mulVecLin ▸ (w182181 hι w919495.1).w983705 t, fun z => w942729.1 (funext fun i => absurd (congrFun
      (inj (Pi.single i 1) (z.le ⟨_, rfl⟩)) i) (by simp))⟩, fun V v le _ ⟨b, e⟩ => e ▸ ((w942729.2 (V.comap ι.mulVecLin) fun x z u =>
        show ι *ᵥ _ ∈ V from ?_).resolve_left fun z => v.2 (eq_bot_iff.2 fun c u => ?_)).ge (Submodule.mem_top (x := b))⟩
    · rw [w168457.w059037]
      exact w215466.1 (w731507 (w072501 v.1.1) (w066881.ge ⟨x, rfl⟩)) _ u
    · obtain ⟨c, rfl⟩ := le u
      rw [(Submodule.mem_bot ℚ).1 (z.le u), map_zero]
      exact zero_mem _
  obtain ⟨ψ, i⟩ := w978337 inj ℚ_[l]
  have e : w934057 ι ℚ_[l] *ᵥ ((w825663 D₂.L ℚ_[l])⁻¹ * ψᵀ * w825663 D.L ℚ_[l]) *ᵥ a = a := by
    rw [mulVec_mulVec, w934057, Matrix.mul_assoc _ ψᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc (w825663 D₂.L _), mul_nonsing_inv _ (w084195 D₂.mem).isUnit,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ ψᵀ, ← transpose_mul, i, transpose_one, Matrix.one_mul,
      nonsing_inv_mul _ (w084195 D.mem).isUnit, one_mulVec]
  rw [← e, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine w951448 (fun ω w g' ⟨u', ⟨σ, f, q⟩, t'⟩ b s => ?_) (w466517 w797567 w460362 w996693 cr w066881 w544947 w399631 (fun ⟨_, _, ⟨c⟩⟩ => w131407 ((w182181 hι w919495.1).v331752
    (U' := ⊤) (fun a _ => inj a) (fun _ _ => trivial) (w970353 on c w399631.1))) _)
  obtain ⟨u, p⟩ := (w748634 D _ k' y w674330).2.1 σ f
  obtain ⟨g, tg⟩ := w412079 (l := l) p
  have m : g ∈ w611110 l (S.C D) k y := w960100 w456038 ⟨u, ⟨σ, f, p⟩, tg⟩
  obtain ⟨β, w747348, w583709, w462446⟩ := w053974 w338389 hι p q tg t'
  obtain rfl : ι = β := ext_iff_mulVec.2 fun x => w390879 w168457 w747348.1 w583709 x (mt.ge trivial)
  obtain ⟨a₁, s₁, r⟩ := w785871 D.mem i (w628522 m) w462446 s
  obtain rfl : b = w246276 _ ι *ᵥ a₁ := w304938 D₂.mem (ext_iff_mulVec.2 (w887737 (V := LinearMap.eqLocus (ad D₂.L _ b).mulVecLin
    (ad D₂.L _ (w246276 _ ι *ᵥ a₁)).mulVecLin) fun v => w621389 (by
      rintro _ ⟨X, x, c, rfl⟩
      show ad D₂.L _ b *ᵥ _ = ad D₂.L _ (w246276 _ ι *ᵥ a₁) *ᵥ _
      rw [← w172034, ← w172034, ← w845727 (w413334 (w327887.2 c)), ← w845727 (w413334 (w327887.2 c)), ← (w168457.v508012 _).w059037, mulVec_mulVec _ (ad _ _ b), r,
        ← mulVec_mulVec]) v (w910061.2.2.2.2.2 trivial)))
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
  exact w224272 (fun ω w => w233919 (w327887.1 w)) (w715784 w168457 (w413334 (w327887.2 w))) _ (lie_mem' m s₁)
set_option maxHeartbeats 800000 in
theorem w439201 (on : w174642.w242089) (w338389 : w365847) (w748634 : w276988) (w797567 : w058947) (w460362 : w416405 S) (X : w209888.Ext S) (w553964 : w938007) (ex : w767836 D U y) (w544947 : w988684 D y U)
    (w919495 : (S.C D).w231743 k y) : ∃ (D₁ : w063846) (φ : w271790 D₁ D), Top.U.w949582 D₁.L D.L φ ∧ LinearMap.range φ.mulVecLin = U ∧
      ∀ V : w579530 D₁.n ℚ_[l], (∀ ω ∈ v325187 D₁.L ℚ, ∀ g ∈ w611110 l (S.C D) k y, ∀ a a₁, w435135 D.L g a →
        ad D.L ℚ_[l] a * w246276 ℚ_[l] φ = w246276 ℚ_[l] φ * ad D₁.L ℚ_[l] a₁ → w246276 _ ω *ᵥ a₁ ∈ V) → ∀ b, b ∈ V := by
  obtain ⟨D₁, φ, w942729, em, hx, hy, hk⟩ := X.w996693.2.2.1 D U y w544947
  obtain ⟨k', w456038, w674330, hk⟩ := hk k w919495
  have w168457 : Top.U.w949582 D₁.L D.L (w234091.w277309 φ) := w095115 (Int.castRingHom ℚ) em.2
  have w510753 : LinearMap.range (w234091.w277309 φ).mulVecLin = U := by
    refine le_antisymm ?_ fun x u => ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨d, A, -, p, q, -⟩ := w404253 x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne'), ← map_smul, ← q, mulVecLin_apply, ← w680328]
      exact (hx _).2 ⟨A, rfl⟩
    · obtain ⟨d, A, -, p, q, -⟩ := w404253 x x
      rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ).2 p.ne')]
      obtain ⟨B, r⟩ := (hx A).1 (q ▸ U.smul_mem _ u)
      exact ⟨w684624 B, (w680328 φ B).symm.trans (r ▸ q)⟩
  have inj : ∀ a, w234091.w277309 φ *ᵥ a = 0 → a = 0 := LinearMap.ker_eq_bot'.1 ((w942729.2 (LinearMap.ker (w234091.w277309 φ).mulVecLin) fun x z u =>
    (w168457.w059037 x z).trans ((congrArg _ u).trans (mulVec_zero _))).resolve_right fun z => w544947.1.2 (by
      rw [← w510753, LinearMap.ker_eq_top.1 z, LinearMap.range_zero]))
  rw [show Lie.w041377 φ = w343542 (w234091.w277309 φ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm] at hy
  have r1 : w379601 D₁ D ⊤ (w234091.w277309 φ) D₁.y₀ y := ⟨w919495.1, fun x _ => ⟨fun x' _ => w168457.w059037 x x', by
    rw [w550753, Matrix.sub_mul, sub_eq_zero] at hy
    rw [← w506176, mulVec_mulVec, hy, ← mulVec_mulVec]
    exact ((w168457.v508012 ℝ).w059037 D₁.y₀ (w729349 x)).symm⟩⟩
  obtain ⟨β, w747348, r2⟩ := r1.symm ⟨w674330.1, fun _ _ _ _ => trivial, fun _ _ => w889875⟩ fun a _ => inj a
  rw [Submodule.map_top, w510753] at r2
  have mt : D₁.v804134 D₁.y₀ = ⊤ := Submodule.eq_top_iff'.2 fun a => by
    have cs : ∀ b, ∀ c ∈ D.w481399 U, ad D.L ℚ (w234091.w277309 φ *ᵥ b) *ᵥ c = 0 := fun b c u => w860166.1 u _ (w510753.le ⟨b, rfl⟩)
    obtain ⟨_, ⟨b, u, rfl⟩, c, v, e⟩ := Submodule.mem_sup.1 (w731507 (V := (D₁.v804134 D₁.y₀).map (w234091.w277309 φ).mulVecLin ⊔ D.w481399 U) ⟨w919495.1,
      fun x p z q => by
        obtain ⟨_, ⟨b, u, rfl⟩, c, v, rfl⟩ := Submodule.mem_sup.1 p
        obtain ⟨_, ⟨b', u', rfl⟩, c', v', rfl⟩ := Submodule.mem_sup.1 q
        rw [w512220, add_mulVec, mulVec_add, mulVec_add, mulVecLin_apply, mulVecLin_apply, cs b c' v', w605519 c, cs b' c v, neg_zero,
          add_zero, zero_add, ← w168457.w059037]
        exact Submodule.add_mem_sup ⟨_, (w958473 w674330.1).2.1 b u b' u', rfl⟩ (w860166.2 fun x w => by
          rw [v511422, w860166.1 v x w, w860166.1 v' x w, w611040, zero_mulVec, mulVec_zero, add_zero]), by
        rw [w384980, w211200, ← add_sub_cancel (w343542 (w234091.w277309 φ) *ᵥ D₁.y₀) y]
        refine Submodule.add_mem_sup ⟨_, (w958473 w674330.1).2.2, rfl⟩ (w796401.2 fun x w => ?_)
        rw [← w510753, ← Submodule.map_top, w211200] at w
        obtain ⟨x, -, rfl⟩ := w
        rw [w605519, mulVecLin_apply, mulVec_mulVec, hy, zero_mulVec, neg_zero]⟩ (ex.2.1 (w510753.le ⟨a, rfl⟩)))
    rwa [sub_eq_zero.1 (w128633 D₁.mem (x := a - b) (ext_iff_mulVec.2 fun x => (inj _ (by
      rw [w168457.w059037, w605519, show w234091.w277309 φ *ᵥ (a - b) = c from (mulVec_sub _ _ _).trans (sub_eq_of_eq_add' e.symm), cs x c v, neg_zero])).trans
        (zero_mulVec x).symm))]
  have w504903 : U.map β.mulVecLin = ⊤ := Submodule.eq_top_iff'.2 fun a => ⟨_, w510753.le ⟨a, rfl⟩, w747348 a trivial⟩
  obtain ⟨ψ, i⟩ := w978337 inj ℚ_[l]
  refine ⟨D₁, _, w168457, w510753, fun V h b => w951448 (fun ω w g₁ m a₁ s => ?_) (w928543 on w338389 w748634 w797567 w460362 X.w996693.1 X.w996693.2.1 w553964 w942729 (w504903 ▸ r2.w983705 ex.1) mt w674330
    (fun s => (w445198.1 ex).2.2 U le_rfl w544947.1.2 ex.1 (r2.v331752 (U' := ⊤) (fun a u z => ?_) (fun _ _ => trivial) s)) b)⟩
  · obtain ⟨u₁, ⟨σ, f, q⟩, t₁⟩ := id m
    obtain ⟨u, p⟩ := (w748634 D _ k y w919495).2.1 σ fun a v => f a (w456038 v)
    obtain ⟨g, t⟩ := w412079 (l := l) p
    have m' : g ∈ w611110 l (S.C D) k y := ⟨u, ⟨σ, fun a v => f a (w456038 v), p⟩, t⟩
    obtain ⟨a, s'⟩ := (w553964 _ D.L l g ⟨_, D.mem⟩ (w098861 m')).1
    obtain ⟨a', s₁, r⟩ := w785871 D₁.mem i (w628522 m) (by
      rw [w112189]; exact (w642718.mul t (.const φ)).eq ((w642718.const φ).mul t₁) fun j => hk σ u u₁ f p q _ (v023688 j)) s'
    obtain ⟨c, -, rfl⟩ := ((w553964 _ D₁.L l _ ⟨_, D₁.mem⟩ (w098861 m)).2 a' s₁).2.1 a₁ s
    rw [mulVec_smul]
    exact V.smul_mem _ (h ω (w327887.2 w) g m' a a' s' r)
  · obtain ⟨a, rfl⟩ := w510753.ge u
    rw [(w747348 a trivial).symm.trans z, map_zero]
end w581521.E7
