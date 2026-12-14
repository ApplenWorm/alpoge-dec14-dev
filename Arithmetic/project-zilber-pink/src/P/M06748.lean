import P.M88074

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Matrix w581521.L w581521.w209888 w581521.E w581521.E.w344946 w581521.Top.U Module NumberField
open w581521.w234091 (w892880 w143237 w680328)
open W (w748115 w039537 v699051)
variable {F : Type} [Field F] [NumberField F] {D₀ D : w063846}
structure w682678 (ι : w271790 D₀ D) (ω : F →+* w427199 D.n ℚ) (e : w427199 D₀.n F) (P : w892880 D₀.n D.n F) : Prop where
  w942729 : v699051 D
  w910061 : ∃ X, w748115 D₀ D ι 1 X
  w481399 : Set.range ω = W.w137743 D
  w502884 : ∀ a, w684624 a ∈ Submodule.span ℤ {v | ∃ (b : 𝓞 F) (x : w295602 D₀.n ℤ), v = ω b *ᵥ ι *ᵥ w684624 x}
  lt : v574918 D₀.L e P
  w168457 : w949582 D.L D₀.L P
  om : ∀ f, P * w246276 F (ω f) = f • P
  io : P * w246276 F ι = e
theorem w063158 [IsTotallyReal F] (s : v699051 D₀) {ε : w427199 D₀.n F} (c : ε ∈ v325187 D₀.L F) (id : ε * ε = ε) (ε0 : ε ≠ 0)
    (e2 : ∀ X ∈ v325187 D₀.L F, ∃ t : F, X * ε = t • ε) : ∃ D ι ω P, w682678 (D := D) ι ω ε P := by
  obtain ⟨m, P, hm, h⟩ := w502884 c id
  obtain ⟨L', l⟩ := h.v056009
  obtain ⟨ω, hω⟩ := h.v407895
  obtain ⟨ι, hι⟩ := h.w042993 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ w715738 D₀.L) => h.v749107 l hι p
  have gen : ∀ f x, P *ᵥ w972854 F (ω f *ᵥ w344946.w277309 ι *ᵥ x) = ε *ᵥ (f • w972854 F x) := fun f x => by
    rw [← w172034, ← w172034, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have w685942 : ∀ x w, P *ᵥ w972854 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ w344946.w277309 ι *ᵥ Pi.single i 1 := fun x w q => h.w115801 (by
    rw [show w972854 F (∑ i, ω (w i) *ᵥ w344946.w277309 ι *ᵥ Pi.single i 1) = ∑ i, w972854 F (ω (w i) *ᵥ w344946.w277309 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [w972854, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, w480835])
  have dq := fun x => w685942 x (P *ᵥ w972854 F x) (by rw [mulVec_mulVec, h.v062926])
  have w653472 : ∀ x, P * w246276 F (ad L' ℚ (w344946.w277309 ι *ᵥ x)) = w246276 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← w824640, l, ← w172034, mulVec_mulVec, hι, h.w382864, w824640]
  have w168457 : ∀ x, w344946.w277309 ι * ad D₀.L ℚ x = ad L' ℚ (w344946.w277309 ι *ᵥ x) * w344946.w277309 ι := fun x => h.w376731 (by
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w653472, Matrix.mul_assoc _ P, hι, ← w824640, w327887.1 c])
  have ker := (s.2 (LinearMap.ker (w344946.w277309 ι).mulVecLin) fun x y (e : w344946.w277309 ι *ᵥ y = 0) => show w344946.w277309 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, w168457, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show w344946.w277309 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        w757076, Matrix.mul_zero])
  have w138154 : ∀ f, ω f ∈ v325187 L' ℚ := fun f => w327887.2 fun z => h.w376731 (by
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, ← w824640, Matrix.smul_mul, l, Matrix.mul_assoc, hω, Matrix.mul_smul])
  have w481399 : ∀ ψ ∈ v325187 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * w246276 F (ψ * w344946.w277309 ι) ∈ v325187 D₀.L F := w062211 fun x => by
      rw [Matrix.mul_assoc, ← w675402, Matrix.mul_assoc, w168457, ← Matrix.mul_assoc ψ, w327887.1 a, Matrix.mul_assoc, w675402,
        ← Matrix.mul_assoc, w653472, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ b
    rw [w155052 D₀.mem b c, ← Matrix.mul_assoc, h.v062926, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← w675402] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, w155052 (pt _ D₀.mem) (w138154 t) (w138154 _), w155052 (pt _ D₀.mem) a (w138154 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.w376731 q, ← mulVec_mulVec]
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, w344946.w277309 ι, ω, P, w801258 (fun z => s.1 ?_) fun a u z => ?_, ⟨(w825663 L' ℤ).det.natAbs,
    ⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, w168457, fun y a => w066167 pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, Set.ext fun ψ => ⟨?_, fun a => w481399 ψ (w327887.2 a)⟩, fun x => ?_, h, l, hω, hι⟩
  · have : D₀.y₀ ∈ w398963 ((⊥ : w508236 m).comap (w344946.w277309 ι).mulVecLin) := w034229.2 ((show w343542 (w344946.w277309 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (w934931 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := w481399 a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, w327887.1 (w138154 _), rfl⟩
  · rintro ⟨f, rfl⟩
    exact w327887.1 (w138154 f)
  · obtain ⟨P₀, q⟩ := h.int
    rw [w685942 (w684624 x) (w974190 F ∘ (P₀ *ᵥ fun i => x i)) (by
      rw [w101144, mulVec_mulVec, ← q]
      exact congrArg _ (funext fun i => (Rat.cast_intCast _).trans (map_intCast (w974190 F) _).symm))]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, Pi.single i 1, by rw [w360149]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {ι : w271790 D₀ D} {ω : F →+* w427199 D.n ℚ} {e : w427199 D₀.n F} {P : w892880 D₀.n D.n F} (i : F →+* w564480 l)
variable (P) in
def w794211 : w295602 D.n ℚ_[l] →ₗ[ℚ_[l]] w295602 D₀.n (w564480 l) :=
  (P.map i).mulVecLin.restrictScalars ℚ_[l] ∘ₗ (Algebra.linearMap ℚ_[l] (w564480 l)).compLeft _
omit [NumberField F] in
theorem w232414 (b : w295602 D.n ℚ_[l]) : w794211 P i b = P.map i *ᵥ (w075445 l ∘ b) := rfl
variable (P) in
structure w588642 (ε : w427199 D.n ℚ_[l]) : Prop where
  c : ε ∈ v325187 D.L ℚ_[l]
  id : ε * ε = ε
  ker : ∀ b, w794211 P i b = 0 ↔ ε *ᵥ b = 0
variable {i} {ε : w427199 D.n ℚ_[l]} {a b : w295602 D.n ℚ_[l]} {V : w579530 D.n ℚ_[l]}
omit [NumberField F] in
theorem w588642.v062926 (t : w588642 P i ε) (b : w295602 D.n ℚ_[l]) : w794211 P i (ε *ᵥ b) = w794211 P i b :=
  sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((t.ker _).2 (by rw [mulVec_sub, mulVec_mulVec, t.id, sub_self])))
omit [NumberField F] in
theorem w588642.inj (t : w588642 P i ε) (u : ε *ᵥ a = a) (v : ε *ᵥ b = b) (h : w794211 P i a = w794211 P i b) : a = b := by
  have := (t.ker (a - b)).1 (by rw [map_sub, h, sub_self])
  rwa [mulVec_sub, u, v, sub_eq_zero] at this
namespace w682678
variable (h : w682678 ι ω e P)
include h
omit [Fact l.Prime] in
theorem w138154 (f : F) : ω f ∈ v325187 D.L ℚ := w327887.2 (h.w481399.le ⟨f, rfl⟩)
omit [Fact l.Prime] in
theorem int (b : 𝓞 F) : ∃ A, ω b = w692049.w277309 A := by
  obtain ⟨P₀, q⟩ := h.lt.int
  obtain ⟨B, r⟩ := h.lt.w042993 (b • P₀)
  refine ⟨B, h.lt.w376731 ((h.om b).trans (Eq.trans ?_ r.symm))⟩
  rw [q, ← Matrix.mul_smul]
  exact congrArg _ (Matrix.ext fun _ _ => (map_mul (w974190 F) _ _).symm)
omit [Fact l.Prime] in
theorem w395834 (a : w295602 D.n ℤ) : w684624 a ∈ Submodule.span ℤ {v | ∃ z x, E.w137743 D ⊤ z ∧ v = w692049.w277309 z *ᵥ ι *ᵥ w684624 x} := by
  refine Submodule.span_mono ?_ (h.w502884 a)
  rintro _ ⟨b, x, rfl⟩
  obtain ⟨A, r⟩ := h.int b
  refine ⟨A, x, fun a _ => ⟨trivial, fun b' _ => w143237 ?_⟩, by rw [r]⟩
  simp only [w680328]
  rw [show w234091.w277309 (ad D.L ℤ a) = _ from w600122 (Int.castRingHom ℚ) a]
  exact w845727 (r ▸ h.w138154 b : w692049.w277309 A ∈ _) _ _
theorem w059037 (a b) : w794211 P i (ad D.L ℚ_[l] a *ᵥ b) = ad D₀.L _ (w794211 P i a) *ᵥ w794211 P i b := by
  rw [w232414, w101144, w600122, (w095115 i h.w168457).w059037, w232414, w232414]
theorem pm {r : ℕ} (A : w892880 D.n r ℚ) (b) : w794211 P i (w246276 ℚ_[l] A *ᵥ b) = (P * w246276 F A).map i *ᵥ (w075445 l ∘ b) := by
  rw [w232414, w101144, w263182, mulVec_mulVec, Matrix.map_mul, w263182]
theorem w613781 (f : F) (b) : w794211 P i (w246276 ℚ_[l] (ω f) *ᵥ b) = i f • w794211 P i b := by
  rw [h.pm, h.om, w232414, ← smul_mulVec]
  exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_mul i _ _)
theorem v361912 (b) : w794211 P i (w246276 ℚ_[l] ι *ᵥ b) = e.map i *ᵥ (w075445 l ∘ b) := by rw [h.pm, h.io]
theorem w855738 (b) : e.map i *ᵥ w794211 P i b = w794211 P i b := by rw [w232414, mulVec_mulVec, ← Matrix.map_mul, h.lt.v062926]
theorem w382967 : e.map i ∈ v325187 D₀.L (w564480 l) ∧ e.map i * e.map i = e.map i := ⟨w931455 i h.lt.cf, by rw [← Matrix.map_mul, h.lt.id]⟩
theorem top {N : w579530 D₀.n (w564480 l)} (u : ∀ b, w794211 P i b ∈ N) (x) : e.map i *ᵥ x ∈ N :=
  w887737 (V := N.comap (e.map i).mulVecLin) (fun v => by
    rw [Submodule.mem_comap, mulVecLin_apply, ← w055028 (w075445 l), ← h.v361912]; exact u _) x
variable (i) in
theorem w922289 : ∃ ε, w588642 P i ε := by
  obtain ⟨ε, c, d, r⟩ := w314679 D.mem (N := LinearMap.ker (w794211 P i)) (w013440.2 fun x b u => by
    rw [LinearMap.mem_ker, h.w059037, LinearMap.mem_ker.1 u, mulVec_zero])
  refine ⟨1 - ε, sub_mem (one_mem _) c, IsIdempotentElem.one_sub d, fun b => ?_⟩
  rw [← LinearMap.mem_ker, ← r, w202096 d, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm]
theorem w006465 (s : ∀ f, ∀ v ∈ V, w246276 ℚ_[l] (ω f) *ᵥ v ∈ V) {c} (m : c ∈ Algebra.adjoin ℚ_[l] (Set.range i)) :
    ∀ w ∈ V.map (w794211 P i), c • w ∈ V.map (w794211 P i) := by
  induction m using Algebra.adjoin_induction with
  | mem c m => exact fun _ ⟨v, u, q⟩ => m.elim fun f r => ⟨_, s f v u, by rw [h.w613781, r, q]⟩
  | algebraMap c => exact fun w u => by rw [algebraMap_smul]; exact Submodule.smul_mem _ c u
  | add a b _ _ p q => exact fun w u => by rw [add_smul]; exact add_mem (p w u) (q w u)
  | mul a b _ _ p q => exact fun w u => by rw [mul_smul]; exact p _ (q w u)
theorem v233583 (t : w588642 P i ε) (s : ∀ f, ∀ v ∈ V, w246276 ℚ_[l] (ω f) *ᵥ v ∈ V) (m : w794211 P i b ∈ Submodule.span (w564480 l) (w794211 P i '' (V : Set _))) :
    ε *ᵥ b ∈ V := by
  let A := Algebra.adjoin ℚ_[l] (Set.range i)
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨φ, q⟩ := (Algebra.linearMap E (w564480 l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap E (w564480 l)).injective)
  have en : ∀ b (t : w564480 l), (fun k => (φ ((t • w794211 P i b) k)).1) = (φ t).1 • w794211 P i b := fun b t => funext fun k => by
    have : w794211 P i b k ∈ A := show ∑ j, i (P k j) * w075445 l (b j) ∈ A from sum_mem fun j _ =>
      A.mul_mem (Algebra.subset_adjoin (Set.mem_range_self _)) (A.algebraMap_mem _)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm (φ t).1]
    exact congrArg Subtype.val (w791576 φ ⟨_, this⟩ t)
  have k : ∀ w ∈ Submodule.span (w564480 l) (w794211 P i '' (V : Set _)), ∀ t : w564480 l, (fun k => (φ ((t • w) k)).1) ∈ V.map (w794211 P i) := fun w u => by
    induction u using Submodule.span_induction with
    | mem w u => exact fun t => by obtain ⟨v, u, rfl⟩ := u; rw [en]; exact h.w006465 s (φ t).2 _ ⟨v, u, rfl⟩
    | zero => exact fun t => by simp only [smul_zero, Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ p q => exact fun t => by simp only [smul_add, Pi.add_apply, map_add]; exact add_mem (p t) (q t)
    | smul c x _ p => exact fun t => by rw [smul_smul]; exact p _
  obtain ⟨v, u, r⟩ := k _ m 1
  rw [en, show φ 1 = 1 from LinearMap.congr_fun q 1, OneMemClass.coe_one, one_smul, ← sub_eq_zero, ← map_sub, t.ker, mulVec_sub,
    sub_eq_zero] at r
  exact r ▸ w224272 (fun X c => (h.w481399.ge (w327887.1 c)).elim fun f q => q ▸ s f) t.c v u
theorem lift (t : w588642 P i ε) {w} (u : ∀ k, w k ∈ Submodule.span ℚ_[l] (Set.range i)) (v : e.map i *ᵥ w = w) :
    ∃ b, ε *ᵥ b = b ∧ w794211 P i b = w := by
  obtain ⟨b, -, q⟩ : w ∈ (⊤ : w579530 D.n ℚ_[l]).map (w794211 P i) := by
    rw [← v, pi_eq_sum_univ' w, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul, ← w480835, ← w055028 (w075445 l), ← h.v361912]
    exact h.w006465 (V := ⊤) (fun _ _ _ => trivial) (Algebra.span_le_adjoin _ _ (u k)) _ ⟨_, trivial, rfl⟩
  exact ⟨ε *ᵥ b, by rw [mulVec_mulVec, t.id], (t.v062926 b).trans q⟩
theorem w962180 (u : a ∈ w831843 D.L V) : w794211 P i a ∈ w831843 D₀.L (Submodule.span (w564480 l) (w794211 P i '' (V : Set _))) :=
  w842896.2 ((Submodule.span_le (p := (Submodule.span (w564480 l) (w794211 P i '' (V : Set _))).comap (ad D₀.L _ (w794211 P i a)).mulVecLin)).2
    fun _ ⟨v, w, q⟩ => Submodule.subset_span ⟨_, w842896.1 u v w, q ▸ h.w059037 a v⟩)
theorem v132842 (w487574 : w638533) (t : w588642 P i ε) (d : w415322 D₀.L (LinearMap.range (e.map i).mulVecLin)) : v921748 D ε := by
  refine ⟨⟨t.id, w327887.1 t.c, ⟨fun z => d.1.1 (eq_bot_iff.2 fun _ ⟨x, q⟩ => q ▸ h.top (N := ⊥) (fun b => (t.ker b).2 (z.le ⟨b, rfl⟩)) x),
    w013440.2 fun x _ ⟨b, q⟩ => ⟨_, (w845727 t.c x b).trans (congrArg _ q)⟩⟩, fun V ⟨z, n⟩ le _ ⟨b, q⟩ => ?_⟩,
    w487574 F _ ω l ε h.int (w406670 (fun X c => Submodule.subset_span ⟨X, h.w481399.ge (w327887.1 c), rfl⟩) t.c) t.id⟩
  obtain ⟨η, c, -, r⟩ := w314679 D.mem n
  obtain ⟨v, u, v0⟩ := (Submodule.ne_bot_iff V).1 z
  refine q ▸ h.v233583 t (fun f w m => ?_) ((w770325 (V := Submodule.span (w564480 l) (w794211 P i '' (V : Set _))) h.w382967.1 h.w382967.2 d
    ((Submodule.ne_bot_iff _).2 ⟨_, Submodule.subset_span ⟨v, u, rfl⟩,
    fun z => v0 (((w202096 t.id).1 (le u)).symm.trans ((t.ker v).1 z))⟩) (Submodule.span_le.2 fun _ ⟨x, _, q⟩ => ⟨_, q ▸ h.w855738 x⟩)
    (h.top fun b => h.w962180 (n.ge trivial))).ge ⟨_, h.w855738 b⟩)
  obtain ⟨x, rfl⟩ := r.ge m
  exact r.le ⟨w246276 _ (ω f) *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, w155052 D.mem c (w413334 (h.w138154 f))]⟩
open Polynomial in
theorem w775305 (t : w588642 P i ε) {i' : F →+* w564480 l} (d : ∃ a, ‖i a‖ ≠ ‖i' a‖) (b) : w794211 P i' (ε *ᵥ b) = 0 := by
  obtain ⟨a, d⟩ := d
  have q : ∀ (j : F →+* w564480 l) (Q : ℚ_[l][X]) b, w794211 P j (aeval (w246276 ℚ_[l] (ω a)) Q *ᵥ b) = aeval (j a) Q • w794211 P j b := fun j Q => by
    induction Q using Polynomial.induction_on with
    | C c =>
      exact fun b => by
        rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_smul, algebraMap_smul]
    | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_smul]
    | monomial k c u =>
      exact fun b => by
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.w613781, mul_smul]
  have z := (t.ker _).1 ((q i (minpoly _ (i a)) b).trans (by rw [minpoly.aeval, zero_smul]))
  rw [mulVec_mulVec, w155052 D.mem t.c (Algebra.adjoin_le (Set.singleton_subset_iff.2 (w413334 (h.w138154 a)))
    (aeval_mem_adjoin_singleton _ _)), ← mulVec_mulVec] at z
  refine (smul_eq_zero.1 ((q i' _ _).symm.trans ((congrArg _ z).trans (map_zero _)))).resolve_left fun r => d ?_
  obtain ⟨σ, s⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) r
  rw [← s, w628956.w440391]
end w682678
end w581521.E7
