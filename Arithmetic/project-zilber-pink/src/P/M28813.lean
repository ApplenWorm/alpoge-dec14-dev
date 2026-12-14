import P.M75207
import P.M20373

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.W
open LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {𝔲 𝔳 M : Type} [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [LieRing 𝔳] [LieAlgebra ℂ 𝔳] [AddCommGroup M] [Module ℂ M]
  [FiniteDimensional ℂ M] {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲}

def v152324 (ρ : 𝔲 →ₗ⁅ℂ⁆ End ℂ M) : 𝔲 →ₗ⁅ℂ⁆ w427199 (finrank ℂ M) ℂ := (LinearMap.toMatrixAlgEquiv (finBasis ℂ M)).toAlgHom.toLieHom.comp ρ
def v345744 {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ) : 𝔲 →ₗ⁅ℂ⁆ End ℂ (Fin m → ℂ) := Matrix.toLinAlgEquiv'.toAlgHom.toLieHom.comp ρ
theorem w727062 {m : ℕ} {ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ} {x} (h : ρ x ^ 2 = 0) : v345744 ρ x ^ 2 = 0 :=
  (map_pow Matrix.toLinAlgEquiv' _ 2).symm.trans (h ▸ map_zero _)

omit [FiniteDimensional ℂ M] in
theorem w956639 {N : Type} [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) {g : End ℂ M} {g' : End ℂ N}
    (h : ∀ x, f (g x) = g' (f x)) (k : ℕ) (x : M) : f ((g ^ k) x) = (g' ^ k) (f x) :=
  (LinearMap.congr_fun (End.commute_pow_left_of_commute (LinearMap.ext h).symm k) x).symm

theorem w007618.w457624 (d : w007618 𝔥 𝓜) (ρ : 𝔲 →ₗ⁅ℂ⁆ End ℂ M) (s : ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0)
    {W : Submodule ℂ M} (h : ∀ x ∈ 𝔥, ∀ w ∈ W, ρ x w ∈ W) (x : 𝔲) : ∀ w ∈ W, ρ x w ∈ W := by
  let e := LinearMap.toMatrixAlgEquiv (finBasis ℂ M)
  let S : Subalgebra ℂ (End ℂ M) :=
    { carrier := {A | ∀ w ∈ W, A w ∈ W}
      mul_mem' := fun a b w m => a _ (b w m)
      add_mem' := fun a b w m => add_mem (a w m) (b w m)
      algebraMap_mem' := fun c _ m => W.smul_mem c m }
  obtain ⟨y, p, q⟩ := Algebra.adjoin_le (S := S.map e.toAlgHom) (Set.image_subset_iff.2 fun y m => ⟨ρ y, h y m, rfl⟩)
    (d.alg _ (v152324 ρ) (fun μ a y b => (map_pow e _ 2).symm.trans (s μ a y b ▸ map_zero e)) x)
  exact e.injective q ▸ p

theorem w490084 {m : ℕ} {ρ : 𝔳 →ₗ⁅ℂ⁆ w427199 m ℂ} {π : 𝔲 →ₗ⁅ℂ⁆ 𝔳} (s : w565168 (π '' 𝓜) ρ) : w565168 𝓜 (ρ.comp π) := fun μ a x b =>
  s _ ⟨μ, a, rfl⟩ _ (b.imp (fun e => (π.map_lie μ x).symm.trans (congrArg π e)) fun e =>
    (π.map_lie μ x).symm.trans ((congrArg π e).trans (map_neg π x)))

variable [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲]
theorem w314679 (I : LieIdeal ℂ 𝔲) : ∃ p : 𝔲 →ₗ⁅ℂ⁆ 𝔲, ∀ x, x - p x ∈ I ∧ p x ∈ Iᶜ ∧ (x ∈ I → p x = 0) ∧ ∀ y ∈ I, ⁅y, p x⁆ = 0 := by
  have c := LieSubmodule.isCompl_toSubmodule.2 (isCompl_compl (x := I))
  have z : ∀ x ∈ I, x ∈ Iᶜ → x = 0 := fun x a b => (inf_compl_eq_bot (a := I)).le ⟨a, b⟩
  have k : ∀ x, x - LinearMap.ofIsCompl c 0 (Submodule.subtype _) x ∈ I ∧ LinearMap.ofIsCompl c 0 (Submodule.subtype _) x ∈ Iᶜ :=
    fun x => by
      obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
      rw [map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
      exact ⟨by simpa using p, by simpa using q⟩
  generalize LinearMap.ofIsCompl c 0 (Submodule.subtype _) = p at k
  refine ⟨⟨p, fun {x y} => sub_eq_zero.1 (z _ ?_ (sub_mem (k _).2 (LieSubmodule.lie_mem _ (k y).2)))⟩, fun x =>
    ⟨(k x).1, (k x).2, fun a => z _ ((I.toSubmodule.sub_mem_iff_right a).1 (k x).1) (k x).2, fun y a =>
      z _ (lie_mem_left ℂ 𝔲 I _ _ a) (LieSubmodule.lie_mem _ (k x).2)⟩⟩
  simpa using sub_mem (add_mem (I.lie_mem (x := x) (k y).1) (lie_mem_left ℂ 𝔲 I _ (p y) (k x).1)) (k ⁅x, y⁆).1
theorem w058309 {x : 𝔲} (h : ∀ y : 𝔲, ⁅x, y⁆ = 0) : x = 0 := w297028.1 ‹_› x fun _ => h _
theorem w454062 (I : LieIdeal ℂ 𝔲) : IsKilling ℂ I := w297028.2 fun x a => Subtype.ext (w297028.1 ‹_› x.1 fun y => by
  obtain ⟨p, h⟩ := w314679 I
  simpa [(h y).2.2.2 _ x.2] using congrArg Subtype.val (a ⟨_, (h y).1⟩))
theorem w404988 (π : 𝔲 →ₗ⁅ℂ⁆ 𝔳) (s : Function.Surjective π) : Function.Bijective (π.comp (π.kerᶜ).incl) := by
  obtain ⟨p, h⟩ := w314679 π.ker
  exact ⟨(injective_iff_map_eq_zero _).2 fun x e => Subtype.ext ((inf_compl_eq_bot (a := π.ker)).le ⟨LieHom.mem_ker.2 e, x.2⟩),
    s.forall.2 fun x => ⟨⟨_, (h x).2.1⟩, (sub_eq_zero.1 ((map_sub π _ _).symm.trans (LieHom.mem_ker.1 (h x).1))).symm⟩⟩
theorem w723405 [LieRingModule 𝔲 M] [LieModule ℂ 𝔲 M] {x : 𝔲} (h : ∀ y, traceForm ℂ 𝔲 M x y = 0) (m : M) : ⁅x, m⁆ = 0 :=
  let R : LieIdeal ℂ 𝔲 := ⟨LinearMap.ker (traceForm ℂ 𝔲 M), fun {_ _} a => LinearMap.ext fun _ =>
    (traceForm_apply_lie_apply' ..).trans (neg_eq_zero.2 (LinearMap.congr_fun (LinearMap.mem_ker.1 a) _))⟩
  have := w454062 R
  triv (F := ℂ) (L := R) (LinearMap.ext₂ fun a b => LinearMap.congr_fun (LinearMap.mem_ker.1 a.2) b.1) ⟨x, LinearMap.ext h⟩ m

theorem w480433 : w861002 := fun 𝔲 _ _ _ _ 𝔥 𝓜 d => by
  obtain ⟨m, ρ, s, i⟩ := d.w085426
  have i' : Function.Injective (v345744 ρ) := Matrix.toLinAlgEquiv'.injective.comp i
  have s' := fun μ a x b => w727062 (s μ a x b)
  refine ⟨?_, fun t h x => i' (LinearMap.ext fun v => ?_), fun 𝔳 _ _ π p => ⟨Set.image_mono d.mem, eq_top_iff.2 fun y _ => ?_,
    ⟨m, ρ.comp ((π.kerᶜ).incl.comp (LieEquiv.ofBijective _ (w404988 π p)).symm.toLieHom), ?_, i.comp
      (Subtype.val_injective.comp (LieEquiv.ofBijective _ (w404988 π p)).symm.injective)⟩, fun k σ a => p.forall.2 fun x =>
        Algebra.adjoin_mono (Set.image_comp σ π _).le (d.alg k _ (w490084 a) x)⟩⟩
  · let _ := LieRingModule.compLieHom (Fin m → ℂ) (v345744 ρ)
    have := LieModule.compLieHom (Fin m → ℂ) (v345744 ρ)
    suffices HasTrivialRadical ℂ 𝔥 from inferInstance
    refine (hasTrivialRadical_iff_no_abelian_ideals ℂ 𝔥).2 fun I _ => eq_bot_iff.2 fun x k => Subtype.ext (w058309 fun y =>
      i ((ρ.map_lie _ y).trans (.trans (sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (d.alg m ρ s y)
        ?_).eq) (map_zero ρ).symm)))
    rintro _ ⟨z, q, rfl⟩
    let J := I ⊓ lowerCentralSeries ℂ 𝔥 𝔥 1
    obtain ⟨C, c⟩ := (w345583 ℂ 𝔲 ‹_› (Fin m → ℂ)).1 ⟨(maxTrivSubmodule ℂ J (Fin m → ℂ)).toSubmodule, fun {x v} =>
      w007618.w457624 d _ s' (W := (maxTrivSubmodule ℂ J (Fin m → ℂ)).toSubmodule) (fun x a w b n => show ⁅n.1.1, ⁅x, w⁆⁆ = 0 by
        rw [leibniz_lie, show ⁅n.1.1, w⁆ = 0 from b n, lie_zero, add_zero]
        exact b ⟨_, lie_mem_left ℂ 𝔥 J _ ⟨x, a⟩ n.2⟩) x v⟩
    obtain rfl : C = ⊥ := by_contra fun n => by
      have := (LieSubmodule.nontrivial_iff_ne_bot ℂ 𝔲 _).2 n
      have : LieModule.IsNilpotent J C := (LieModule.isNilpotent_iff_forall' (R := ℂ)).2 fun x => w179504 (M := C) (n := x.1) x.2.2
        fun y => congrArg Subtype.val (trivial_lie_zero I I ⟨_, x.2.1⟩ ⟨_, lie_mem_left ℂ 𝔥 I _ _ x.2.1⟩)
      have := nontrivial_max_triv_of_isNilpotent ℂ J C
      obtain ⟨v, v0⟩ := exists_ne (0 : maxTrivSubmodule ℂ J C)
      exact v0 (Subtype.ext (Subtype.ext (c.inf_eq_bot.le ⟨fun n => congrArg Subtype.val (v.2 n), v.1.2⟩)))
    exact sub_eq_zero.1 ((ρ.map_lie _ z).symm.trans ((congrArg ρ (i' ((LinearMap.ext fun v => (eq_top_of_isCompl_bot c).ge
      (LieSubmodule.mem_top v) ⟨⁅x, (⟨z, q⟩ : 𝔥)⁆, lie_mem_left ℂ 𝔥 I _ _ k, LieSubmodule.lie_mem_lie trivial trivial⟩).trans
        (map_zero _).symm))).trans (map_zero ρ)))
  · exact w007618.w457624 d ((LinearMap.prodMapAlgHom ℂ _ _).toLieHom.comp ⟨(v345744 ρ).toLinearMap.prod (v345744 (ρ.comp t)).toLinearMap,
      Prod.ext ((v345744 ρ).map_lie _ _) ((v345744 (ρ.comp t)).map_lie _ _)⟩) (fun μ a y b => (map_pow (LinearMap.prodMapAlgHom ℂ _ _)
        _ 2).symm.trans ((congrArg _ (Prod.ext (s' μ a y b) (w727062 (w490084 (fun _ ⟨ν, e, r⟩ => r ▸ (h ν (d.mem e)).symm ▸
          s ν e) μ a y b)))).trans (map_zero _))) (W := LinearMap.id.graph)
      (fun y a w (b : w.2 = w.1) => show v345744 ρ (t y) w.2 = v345744 ρ y w.1 by rw [h y a, b]) x (v, v) rfl
  · obtain ⟨x, rfl⟩ := p y
    exact LieIdeal.mem_comap.1 (LieSubmodule.lieSpan_le.2 (fun μ a => LieIdeal.mem_comap.2 (LieSubmodule.subset_lieSpan
      (Set.mem_image_of_mem π a))) (d.gen.ge (LieSubmodule.mem_top x)))
  · rintro _ ⟨μ, a, rfl⟩
    refine (w404988 π p).2.forall.2 fun y b => (congrArg (fun z : ↥π.kerᶜ => ρ z ^ 2)
      ((LieEquiv.ofBijective _ (w404988 π p)).symm_apply_apply y)).trans (s μ a y (b.imp (fun e => ?_) fun e => ?_))
    · exact congrArg Subtype.val ((w404988 π p).1 (a₁ := ⁅μ, y⁆) ((π.map_lie μ y).trans e))
    · exact congrArg Subtype.val ((w404988 π p).1 (a₁ := ⁅μ, y⁆) (a₂ := -y) ((π.map_lie μ y).trans (e.trans (map_neg _ y).symm)))

theorem w776193 {m : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ) {e : 𝔲} (h : IsNilpotent (LieAlgebra.ad ℂ 𝔲 e)) : IsNilpotent (ρ e) := by
  refine w230523.N.w870546 (.id ℂ) Function.injective_id (.id ℂ) (ρ e) fun μ r => ⟨μ, rfl, w230523.N.w648953 ⊥ ρ.range.toSubmodule
    (Set.range ρ) ((Submodule.mem_comap (f := ρ.toLinearMap)).1 (Submodule.span_le.2 ?_
      ((LieSubmodule.lieIdeal_oper_eq_linear_span' ⊤ ⊤).le (w323419.ge (LieSubmodule.mem_top e))))) (fun _ a => ρ.range.lie_mem ⟨e, rfl⟩ a) ?_ r⟩
  · rintro _ ⟨x, -, y, -, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, ρ.map_lie x y⟩
  rintro ν n _ ⟨x, rfl⟩ a r -
  rw [Submodule.disjoint_def.1 (End.disjoint_genEigenspace _ n ⊤ ⊤) _ a ((End.mem_maxGenEigenspace _ _ _).2 (h.imp fun k z => by
    rw [zero_smul, sub_zero]
    exact (w956639 ρ.toLinearMap (g := LieAlgebra.ad ℂ 𝔲 e) (g' := toEnd ℂ _ _ (ρ e)) (ρ.map_lie e) k x).symm.trans
      (by simp [z]))),
    zero_mul, Matrix.trace_zero]

omit [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲] in
open IsNilpotent LinearMap in
theorem w206903 {m N : ℕ} (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ) {e : 𝔲} (h : IsNilpotent (ρ e)) (z : LieAlgebra.ad ℂ 𝔲 e ^ N = 0) (x : 𝔲) :
    ρ ((∑ j ∈ Finset.range N, (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔲 e ^ j) x) = exp (ρ e) * ρ x * exp (-ρ e) := by
  have k : ∀ j, ρ ((LieAlgebra.ad ℂ 𝔲 e ^ j) x) = (mulRight ℂ (-ρ e) + mulLeft ℂ (ρ e)) ^ j • ρ x := fun j =>
    w956639 ρ.toLinearMap (fun y => (ρ.map_lie e y).trans
      (show ρ e * ρ y - ρ y * ρ e = ρ y * -ρ e + ρ e * ρ y by rw [mul_neg, neg_add_eq_sub])) j x
  have l := (isNilpotent_mulLeft_iff ℂ _).2 h
  have r := (isNilpotent_mulRight_iff ℂ _).2 h.neg
  have c := (commute_mulLeft_right (R := ℂ) (ρ e) (-ρ e)).symm
  have := exp_smul_eq_sum ((k N).symm.trans (by simp [z])) (c.isNilpotent_add r l)
  obtain ⟨n, p⟩ := h
  have q : (-ρ e) ^ n = 0 := by rw [neg_pow, p, mul_zero]
  rw [exp_add_of_commute c r l, exp_eq_sum (k := n) (by rw [pow_mulRight, q, mulRight_zero_eq_zero]),
    exp_eq_sum (k := n) (by rw [pow_mulLeft, p, mulLeft_zero_eq_zero])] at this
  rw [exp_eq_sum p, exp_eq_sum q, LinearMap.sum_apply, map_sum]
  refine .trans (Finset.sum_congr rfl fun j _ => ?_) (this.symm.trans (by
    rw [Finset.mul_sum _ _ (_ * ρ x), Finset.sum_mul _ _ (ρ x)]
    simp only [End.smul_def, End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, pow_mulRight, pow_mulLeft,
      mulRight_apply, mulLeft_apply, mul_smul_comm, smul_mul_assoc]))
  rw [LinearMap.smul_apply, map_smul, k, ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_inv, Rat.cast_natCast]

def w300119 (α : End ℂ 𝔲) : Prop := ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ), ∃ g : (w427199 m ℂ)ˣ, ∀ x, ρ (α x) = g * ρ x * g⁻¹
theorem w304938 : Function.Injective (v152324 (LieAlgebra.ad ℂ 𝔲)) := (LinearMap.toMatrixAlgEquiv (finBasis ℂ 𝔲)).injective.comp
  ((injective_iff_map_eq_zero (LieAlgebra.ad ℂ 𝔲)).2 fun _ e => w058309 (LinearMap.congr_fun e))
theorem w857745 (w391106 : w102575) [IsKilling ℂ 𝔥] (H : LieSubalgebra ℂ 𝔥) [H.IsCartanSubalgebra] (μ : 𝔥)
    (s : (LieAlgebra.ad ℂ 𝔥 μ).IsSemisimple) : ∃ α, w300119 α ∧ ∃ ν ∈ H, α μ.1 = ν.1 := by
  obtain ⟨w, a, b⟩ := w391106 𝔥 H μ s
  suffices ∃ α, w300119 α ∧ α μ.1 = Subtype.val _ from this.imp fun _ p => ⟨p.1, _, b, p.2⟩
  clear b
  induction w with
  | nil => exact ⟨1, fun _ _ => ⟨1, by simp⟩, rfl⟩
  | cons e w ih =>
    obtain ⟨α, p, q⟩ := ih fun e m => a e (.tail _ m)
    have n : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ), IsNilpotent (ρ e.1) := fun m ρ => w776193 (ρ.comp 𝔥.incl) (a e (.head _))
    obtain ⟨N, z⟩ := (IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv (finBasis ℂ 𝔲)).injective (r := LieAlgebra.ad ℂ 𝔲 e)).1
      (n _ (v152324 (LieAlgebra.ad ℂ 𝔲)))
    refine ⟨_ * α, fun m ρ => (p m ρ).elim fun g r => ⟨⟨_, _, (n m ρ).exp_mul_exp_neg_self, (n m ρ).exp_neg_mul_exp_self⟩ * g,
      fun x => (w206903 ρ (n m ρ) z _).trans (by simp only [r, mul_inv_rev, Units.val_mul, mul_assoc]; rfl)⟩,
      w304938 ((w206903 (v152324 (LieAlgebra.ad ℂ 𝔲)) (n _ _) z _).trans ?_)⟩
    rw [q]
    exact (w206903 ((v152324 (LieAlgebra.ad ℂ 𝔲)).comp 𝔥.incl) (e := e) (n _ (v152324 (LieAlgebra.ad ℂ 𝔲))) (by
      simpa [(LinearMap.isNilpotent_iff_charpoly _).1 (a e (.head _))] using (LieAlgebra.ad ℂ 𝔥 e).aeval_self_charpoly) _).symm
theorem w007618.w857745 (d : w007618 𝔥 𝓜) {α : 𝔲 → End ℂ 𝔲} (h : ∀ μ ∈ 𝓜, w300119 (α μ) ∧ α μ μ ∈ 𝔥) : w007618 𝔥 ((fun μ => α μ μ) '' 𝓜) := by
  have k : ∀ m (ρ : 𝔲 →ₗ⁅ℂ⁆ w427199 m ℂ), w565168 ((fun μ => α μ μ) '' 𝓜) ρ ↔ w565168 𝓜 ρ := fun m ρ =>
    Set.forall_mem_image.trans (forall₂_congr fun μ a => by
      obtain ⟨g, p⟩ := (h μ a).1 _ (v152324 (LieAlgebra.ad ℂ 𝔲))
      obtain ⟨g', p'⟩ := (h μ a).1 m ρ
      have i : Function.Injective (α μ) := fun x y e => w304938 (by
        simpa only [p, Units.mul_left_inj, Units.mul_right_inj] using congrArg (v152324 (LieAlgebra.ad ℂ 𝔲)) e)
      refine (LinearMap.surjective_of_injective i).forall.trans (forall_congr' fun x => ?_)
      rw [show ⁅α μ μ, α μ x⁆ = α μ ⁅μ, x⁆ from w304938 (by
        simp only [LieHom.map_lie, p, Ring.lie_def, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]),
        ← map_neg, i.eq_iff, i.eq_iff, p', Units.conj_pow, Units.mul_left_eq_zero, Units.mul_right_eq_zero])
  refine ⟨Set.image_subset_iff.2 fun μ a => (h μ a).2, top_le_iff.1 (d.gen.ge.trans (LieSubmodule.lieSpan_le.2 fun μ a => ?_)),
    d.w085426.imp fun m => .imp fun ρ a => ⟨(k m ρ).2 a.1, a.2⟩, fun m ρ a => d.alg m ρ ((k m ρ).1 a)⟩
  obtain ⟨p, q⟩ := w314679 (LieSubmodule.lieSpan ℂ 𝔲 ((fun μ => α μ μ) '' 𝓜))
  obtain ⟨g, r⟩ := (h μ a).1 _ ((v152324 (LieAlgebra.ad ℂ 𝔲)).comp p)
  have := (r μ).symm
  rw [LieHom.comp_apply _ _ (α μ μ), (q _).2.2.1 (LieSubmodule.subset_lieSpan ⟨μ, a, rfl⟩), map_zero, Units.mul_left_eq_zero,
    Units.mul_right_eq_zero, LieHom.comp_apply, map_eq_zero_iff _ w304938] at this
  simpa [this] using (q μ).1

end w581521.w260135.W
