import P.M94713
import P.M18398

set_option autoImplicit false
open MvPolynomial
namespace w675311

theorem w472112 : w519771 → w274341 → w962625 → w199437 → w090445 → v129616 := by
  intro w582664 gb fb cr w636601 N c k J _ _ _ G rk w544947 L _ φ x on
  classical
  obtain ⟨ι, κ, hΔ⟩ := rk L φ x on
  haveI : CharZero L := charZero_of_injective_ringHom φ.injective
  obtain ⟨w747348, w583709, -⟩ := (gb N k J G).2.2.2 L φ
  have w462446 := ((gb N k (Fin c) (G ∘ ι)).2.2.2 L φ).1
  obtain ⟨s1, s2, -, w886459, -⟩ := w582664 N L (gen (w910061 φ G))
  obtain ⟨-, -, -, -, -, -, w550863⟩ := w582664 N k (gen G)
  have d : eval x (v015178 (w910061 φ (G ∘ ι)) id κ) ≠ 0 := by
    rw [show v015178 (w910061 φ (G ∘ ι)) id κ = v015178 (w910061 φ G) ι κ from rfl, w583709, eval_map]
    exact hΔ
  have w802905 : w662836 (gen (w910061 φ G)) (RingHom.id L) x := by
    rw [w747348]
    exact ((w550863 L φ).2.1 L (RingHom.id L) x).1.2 (by rwa [RingHom.id_comp])
  have w937026 : ∀ f ∈ v609327 (gen (w910061 φ G)), eval x f = 0 := fun f hf =>
    (eval₂_id f).symm.trans (((w886459 L (RingHom.id L) x).1.2 w802905).2 f hf)
  have mem : ∀ l, w910061 φ G l ∈ v609327 (gen (w910061 φ G)) := fun l => s1 (Ideal.subset_span ⟨l, rfl⟩)
  have hW : ∀ j, ∀ f ∈ v609327 (gen (w910061 φ G)), ∑ i, pderiv i f * w627130 (w910061 φ (G ∘ ι)) κ j (X i) ∈ v609327 (gen (w910061 φ G)) := fun j => by
    have a : ∀ f ∈ gen (w910061 φ G), ∑ i, pderiv i f * w627130 (w910061 φ (G ∘ ι)) κ j (X i) ∈ v609327 (gen (w910061 φ G)) := fun f hf => by
      refine Submodule.span_induction
        (p := fun f _ => ∑ i, pderiv i f * w627130 (w910061 φ (G ∘ ι)) κ j (X i) ∈ v609327 (gen (w910061 φ G))) ?_ (by simp)
        (fun a b _ _ ha hb => ?_) (fun a b hb h => ?_) hf
      · rintro _ ⟨l, rfl⟩
        have e : w627130 (w910061 φ (G ∘ ι)) κ j (w910061 φ G l) =
            v015178 (w910061 φ G) (Fin.cons l ι : Fin (c + 1) → J) (Fin.cons j κ : Fin (c + 1) → Fin N) :=
          congrArg Matrix.det (Matrix.ext fun a b => Fin.cases rfl (fun _ => rfl) a)
        rw [← (cr N c L _ κ j).1, e, w583709, w747348]
        exact (w550863 L φ).1 (Ideal.mem_map_of_mem _ (w544947 _ _))
      · simp only [map_add, add_mul, Finset.sum_add_distrib]
        exact Ideal.add_mem _ ha hb
      · rw [smul_eq_mul, w344859.w360058]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_right _ _ (s1 hb))
    intro f hf
    refine s2.le (show v795985 (v609327 (gen (w910061 φ G))) _ from fun l => ?_)
    obtain ⟨e, he⟩ := (show v795985 _ f from hf) l
    have := a _ he
    rw [w344859.w360058] at this
    exact ⟨e, (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ hf)).1 this⟩
  obtain ⟨w630743, w367541⟩ := w636601 N c L (w910061 φ (G ∘ ι)) κ x (fun i => w937026 _ (mem (ι i))) d
  have le : gen (w910061 φ (G ∘ ι)) ≤ v609327 (gen (w910061 φ G)) := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact mem (ι i))
  have w595371 : ∀ l, ∃ h, eval x h ≠ 0 ∧ h * w910061 φ G l ∈ gen (w910061 φ (G ∘ ι)) := fun l => w367541 _ _ fun r => by
    obtain ⟨q, w087246, w105579⟩ := w630743 (w910061 φ G l) r
    have := w344859.v537254 κ x _ d (fun j i => w627130 (w910061 φ (G ∘ ι)) κ j (X i)) (fun j => (cr N c L _ κ j).2.2.1) _ w937026 hW r q w087246
      ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_left (mem l))).1 (sup_le_sup_right le _ w105579))
    rwa [this, map_zero, sub_zero] at w105579
  choose h h1 h2 using w595371
  letI := φ.toAlgebra
  have w807418 := fun π => (fb N k L (gen (G ∘ ι))).2.2 Unit J (fun j _ => G j) (fun _ => ∏ l, h l) π fun j => by
    rw [Fintype.sum_unique]
    show w910061 φ G j * ∏ l, h l ∈ (gen (G ∘ ι)).map (map φ)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_comm, mul_assoc]
    exact w462446.le (Ideal.mul_mem_left _ _ (h2 j))
  choose g g1 g2 using w807418
  obtain ⟨π, hπ⟩ := w344859.v105279 x (∏ l, h l) (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => h1 l) (fun π => g π ()) fun π => g1 π ()
  refine ⟨ι, κ, g π (), fun j => ?_, ?_⟩
  · have := g2 π j
    rwa [Fintype.sum_unique, mul_comm] at this
  · rw [eval₂_mul]
    exact mul_ne_zero hπ hΔ

end w675311
