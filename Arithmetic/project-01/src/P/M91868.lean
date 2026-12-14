import P.M17918
import P.M63234
import P.M53318

set_option autoImplicit false
noncomputable section
namespace w675311.C.w678560
open MvPolynomial NumberField Module IntermediateField w341306 w675311.w785506 w675311.B w675311.B.w980207
variable {N n d c : ℕ} {K : Type} [Field K] [NumberField K]

def Q (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure K))) (I : Ideal (v288669 N K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
      RingHom.ker (aeval t : _ →ₐ[AlgebraicClosure K] R) = P

theorem v233583 (w582664 : w519771) (gb : w274341) (fb : w962625) (ge : v129616) (w733344 : w737261) (pb : w744221) {S} {B : ℝ} {I : Ideal (v288669 N K)}
    (g : w785506.v407544 n d S I) (h : w575156 n c B I) : n + 1 ≤ N ∧ ∃ χ : v288669 (n + 1) K, χ ≠ 0 ∧ χ.totalDegree ≤ c ∧
      (∀ α, Height.logHeight₁ (χ.coeff α) ≤ B) ∧ ∃ P ∈ (Ideal.span {map (algebraMap K (AlgebraicClosure K)) χ}).minimalPrimes, Q P I := by
  classical
  let Ω := AlgebraicClosure K
  obtain ⟨L, R, _, _, _, _, _, x, t, χ, lc, fx, gt, c0, w130284, w685942, ht⟩ := h
  have w457948 : w887255 n d 0 0 (I.map (map (algebraMap K L))) := up w582664 fb ⟨g.2.1, g.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _,
    fun k _ φ y w253539 z => (g.1.smooth k φ y w253539 z).imp fun w q => ⟨1, q.1, q.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨s, w357546, e⟩ := w002935 w582664 gb ge w457948
  obtain ⟨R₀, _, _, x₀, g₀, r₀, u₀⟩ := pb N n d L s _ w357546 (by rw [w059183 fb, e]; exact (w844389 w582664 (up w582664 fb w457948)).2.1)
  have w507285 : w029298 (Subtype.val : s → _) x := ⟨⟨fun z => g₀.1.1 (funext fun l => ((w844389 w582664 w457948).2.2 l ((fx.1 _ 1 (isHomogeneous_X L l)).2 (by simp [z]))).elim),
    fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e)).trans (fx.1 p k h)⟩, fx.2⟩
  obtain ⟨pt, -, un, ex⟩ := w733344 N d L R s _ x w357546.1 w507285
  obtain ⟨ε⟩ := un R₀ x₀ g₀
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨⟨R', _, _, j, li⟩, ex⟩ := ex Ω φ.toRingHom
  have w002764 := (ex R' j (fun a h => (IntermediateField.mem_bot.1 (u₀ _ (h.algHom ε.toAlgHom))).elim fun b q => IntermediateField.mem_bot.2 ⟨b, ε.injective ((ε.commutes b).trans q)⟩) li).1
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have e' : v609327 (gen (w910061 φ.toRingHom (Subtype.val : s → _))) = I.map (map (algebraMap K Ω)) := (w059183 fb _).trans (by
    rw [e, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).trans (congrArg (map · p) φ.comp_algebraMap)))
  have w691979 : ∀ p, aeval (j ∘ t) (map φ.toRingHom p) = j (aeval t p) := RingHom.congr_fun (show (aeval (j ∘ t) : _ →ₐ[Ω] R').toRingHom.comp (map φ.toRingHom) = j.comp (aeval t : _ →ₐ[L] R).toRingHom from
    ringHom_ext (fun a => by simp [li.1]) fun i => by simp)
  have gt' : adjoin Ω (Set.range (j ∘ t)) = ⊤ := top_le_iff.1 (li.2.1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff L t a).1 (gt.ge trivial)
    exact (mem_adjoin_range_iff Ω _ _).2 ⟨map φ.toRingHom p, map φ.toRingHom q, by rw [w691979, w691979, map_div₀]⟩)))
  have fx' : w199692 (I.map (map (algebraMap K Ω))) (j ∘ x) := ⟨fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e')).symm.trans (w002764.1.2 p k h), w002764.2⟩
  have mm : map φ.toRingHom (map (algebraMap K L) χ) = map (algebraMap K Ω) χ :=
    (MvPolynomial.map_map _ _ χ).trans (congrArg (map · χ) φ.comp_algebraMap)
  refine ⟨?_, χ, c0, w685942, ht, _, w030467 (j ∘ t) gt' (li.2.2.trans (ε.trdeg_eq.trans r₀))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K Ω).injective)).2 c0) (by rw [← mm, w691979, w130284, map_zero]), R', _, _, _, _, fx', gt', rfl⟩
  have on := ((w582664 N L _).2.2.2.1 R (algebraMap L R) x).1.2 pt.1
  obtain ⟨w, hw, -⟩ := g.1.smooth R ((algebraMap L R).comp (algebraMap K L)) x on.1 fun f m =>
    (eval₂_map (algebraMap K L) x (algebraMap L R) f).symm.trans (on.2 _ (e.ge (Ideal.mem_map_of_mem _ m)))
  simpa using hw.fintype_card_le_finrank
end w675311.C.w678560

namespace w675311.C
open NumberField Module w675311.B
theorem w424447 : w725441 → w290130 → w339860 := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.w382273 f g).2 a b).1
  have mu := fun f g a b => ((o.w382273 f g).2 a b).2.1
  have w857491 := fun f g a b => ((o.w382273 f g).2 a b).2.2.1
  have c1 := ad _ _ cc (Computable.const 1)
  refine ⟨fun σ => 16 * σ ^ 2 * (c σ + 1) * (c σ + 1) ^ σ + c σ, ad _ _ (mu _ _ (mu _ _ (mu _ _ (Computable.const 16)
    (w857491 _ _ Computable.id (Computable.const 2))) c1) (w857491 _ _ c1 Computable.id)) cc, fun σ N n d K _ _ S l => ?_⟩
  have k := fun I g => w678560.v233583 o.sat o.gen o.field o.w891976 o.w689634 o.w181810 g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ w341306.w063834.v966035 S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [w341306.w063834.v966035, Real.log_abs]
    linarith
  have c0 : (0 : ℝ) ≤ c σ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.w063317 K ((c σ + 1) * w341306.w063834.v966035 S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := w678560.v655071 (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => w785506.v407544 n d S J ∧ w678560.Q P J, (Nat.cast_le.2 Finset.card_image_le).trans f1, fun I g => ?_⟩
  obtain ⟨-, χ, x0, w685942, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => w785506.v407544 n d S J ∧ w678560.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := w980207.v939934 t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 w685942 (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, w980207.w754151 f₁ η w⟩
end w675311.C
