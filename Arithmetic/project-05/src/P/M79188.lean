module
public import P.M53298

@[expose] public section

noncomputable section
namespace w387988.w430892.w793169
open w439130.V MvPolynomial

variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w557432 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := dif_pos hx

theorem v511997 : z.val 1 = 1 := by
  rw [w557432 z (one_mem _)]
  exact map_one z.φ

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem _)]
  exact map_zero z.φ

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (add_mem hx hy), ← map_add]
  rfl

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z hx, w557432 z hy, w557432 z (mul_mem hx hy), ← map_mul]
  rfl

theorem v082918 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∑ a ∈ s, f a) ∈ z.A ∧ z.val (∑ a ∈ s, f a) = ∑ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simpa using v767216 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h1 h2, by rw [v854966 z h1 h2, h3]⟩

theorem w427006 {α : Type} (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, f a ∈ z.A) :
    (∏ a ∈ s, f a) ∈ z.A ∧ z.val (∏ a ∈ s, f a) = ∏ a ∈ s, z.val (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨one_mem _, by simpa using v511997 z⟩
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_mem h1 h2, by rw [v939105 z h1 h2, h3]⟩

theorem v422543 {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← v511997 z, ← mul_inv_cancel₀ h0, v939105 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem v834441 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (hxy : x / y ∈ z.A) (hy0 : z.val y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  have w049452 : y ≠ 0 := fun h => hy0 (by rw [h, v767216])
  rw [eq_div_iff hy0, ← v939105 z hxy hy, div_mul_cancel₀ _ w049452]

variable {k : Type} [Field k] [Algebra k K]

def w978319 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem w734507 (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k) :
    w978319 z hk c = z.val (algebraMap k K c) := (w557432 z (hk c)).symm

theorem w921950 (hk : ∀ c : k, algebraMap k K c ∈ z.A) {σ : Type} (w : σ → K) (hw : ∀ l, w l ∈ z.A)
    (p : MvPolynomial σ k) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = eval₂ (w978319 z hk) (fun l => z.val (w l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [w734507] using hk a
  | add p q hp hq =>
    rw [map_add, eval₂_add]
    exact ⟨add_mem hp.1 hq.1, by rw [v854966 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p l hp =>
    rw [map_mul, eval₂_mul, aeval_X, eval₂_X]
    exact ⟨mul_mem hp.1 (hw l), by rw [v939105 z hp.1 (hw l), hp.2]⟩

end w387988.w430892.w793169
