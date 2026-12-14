import P.M86899
import P.M22110
import P.M24432

set_option autoImplicit false
noncomputable section
namespace w258468.w743976
open MvPolynomial IntermediateField Set
open w740347.w196953.J (w707046)
open w341306.w618655 (w787591 v375591)

theorem w185353 (w142557 : w258468.w332352) (w499272 : w258468.w764964) (w676138 : w803620.w846000) : w258468.w811810 := by
  intro k K _ _ cl _ _ φ ι _ y s r η n m f top tb pb
  obtain ⟨a, η', q, χ, A, B, i, v, ha, hq, hη, w754120, w929975, w010438, w403806, z, q0, w087246, w875734, w168633, w022064, e⟩ := pb
  obtain ⟨c1, c2⟩ := w142557 k K φ ι y
  choose a₀ w986238 using fun l => c1 n _ (ha l)
  choose q₀ eq using fun o => c1 n _ (hq o).1
  obtain rfl : a = φ ∘ algebraMap k K ∘ a₀ := funext fun l => (w986238 l).symm
  obtain rfl : q = φ.comp (algebraMap k K) ∘ q₀ := funext fun o => (eq o).symm
  have w302158 : ∀ {τ : Type} (w : τ → K), Sum.elim (φ ∘ algebraMap k K ∘ a₀) (φ ∘ w) = φ ∘ Sum.elim (algebraMap k K ∘ a₀) w := fun w => funext fun o => by
    cases o <;> rfl
  have w942729 : ∀ {τ : Type} (w : τ → K) o, Sum.elim (algebraMap k K ∘ a₀) w o ∈ adjoin k (range w) := fun w =>
    Sum.rec (fun l => (adjoin k (range w)).algebraMap_mem (a₀ l)) fun j => subset_adjoin k _ (mem_range_self j)
  rw [w302158] at hq
  choose w009972 eη using fun o => w341306.w618655.w534748.w447429 φ (hq o).2
  obtain rfl : η' = φ ∘ w009972 := funext fun o => (eη o).symm
  obtain ⟨χ, -, rfl⟩ := (c2 _).1 n χ w754120
  obtain ⟨A, -, rfl⟩ := (c2 _).1 n A w929975
  obtain ⟨B, -, rfl⟩ := (c2 _).1 n B w010438
  rw [w302158] at hη
  have top' : adjoin k (range w009972) = ⊤ := top_le_iff.1 (top ▸ adjoin_le_iff.2 (range_subset_iff.2 fun o => w400501 ((w341306.w618655.w534748.w972899 φ).1 (hη o)) _ (w942729 w009972)))
  have w200568 : ∀ j, ∃ w, v375591 n (Sum.elim (algebraMap k K ∘ a₀) (w009972 ∘ some)) (η (.inr j)) w ∧ ∀ c, v c j = φ (w (.inr c)) := fun j => by
    obtain ⟨v', h⟩ := w022064 j
    replace h : v375591 n (φ ∘ Sum.elim (algebraMap k K ∘ a₀) (w009972 ∘ some)) (φ (η (.inr j))) (Sum.elim v' (v · j)) := w302158 (w009972 ∘ some) ▸ h
    choose w hw using w341306.w618655.w534748.w640062 φ h
    rw [← funext hw] at h
    exact ⟨w, (w341306.w618655.w534748.v485831 φ).1 h, fun c => (hw (.inr c)).symm⟩
  choose w w641249 hw using w200568
  have w995763 : IsTranscendenceBasis k (w009972 ∘ some) := w533037 tb fun j => w933625 (w641249 j) _ (w942729 _)
  obtain ⟨D, w357546, -⟩ := (w676138 k K (show (⊤ : IntermediateField k K).FG from top ▸ fg_adjoin_of_finite (finite_range η)) (Fin r) _ w995763).1
  have w626790 : (Matrix.of v).det = φ (w707046 D (η ∘ .inr)) := by
    rw [w707046, RingHom.map_det]
    congr 1
    ext c j
    refine (hw j c).trans (congrArg φ (w399388 (w641249 j) (D c) (.inr c) (Sum.rec (fun l => ?_) fun b => ?_)))
    · exact ((D c).map_algebraMap (a₀ l)).trans (if_neg Sum.inr_ne_inl).symm
    · exact (w357546.dual c b).trans (if_congr Sum.inr_injective.eq_iff.symm rfl rfl)
  rw [pderiv_map, w168338] at w087246
  rw [w168338] at q0 w875734
  rw [w201548] at z
  rw [w201548, w201548, w626790, Function.comp_apply, ← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  let _ : Algebra k ℂ := (φ.comp (algebraMap k K)).toAlgebra
  exact ⟨w009972, q₀, χ, A, B, i, D, top', w357546, ((w499272 k ℂ _).1 cl χ).1 w403806, (map_eq_zero φ).1 z, (map_eq_zero _).1 q0, (map_ne_zero _).1 w087246, (map_ne_zero _).1 w875734,
    (map_eq_zero (φ.comp (algebraMap k K))).1 w168633, φ.injective e⟩
end w258468.w743976
