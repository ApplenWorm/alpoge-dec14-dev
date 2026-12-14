module
public import P.M00728
import P.M33498
import P.M76217

@[expose] public section

noncomputable section
namespace w439130.V.w214750.w772755
open w439130.V.w564828.w772755 (v333374)
open w439130.V.w564828.w772755.w969463 (w177913 w142392 w349986 w298223
  w576692 v986020)
open w439130.v262029.w374723.w374404 (v854966 v939105 v082918 w427006 v767216 v286949)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def w281089 (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = v333374 (v ∘ a) f}

private def w938147 (k : ℕ) : Subring K := Subring.closure (w281089 v F k)

private def w589832 (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ w938147 v F (m - n), φ = κ • v333374 (v ∘ a)}

private theorem w121886 (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    v333374 (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ v333374 (v ∘ a) := by
  rw [w177913]
  simp [Function.comp_def]

private theorem w660328 {k l : ℕ} (h : k ≤ l) : w938147 v F k ≤ w938147 v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem w935975 {f : K} (hf : f ∈ F) : f ∈ w938147 v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [w142392]; rfl⟩

private theorem w129853 (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ w938147 v F k) :
    v b y ∈ w938147 v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [w121886]
    rfl
  | zero => simp
  | one => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (w660328 v F k.le_succ hx') hy)
      (mul_mem (w660328 v F k.le_succ hy') hx)

private theorem w705006 (c : Fin r → K) (hc : ∀ b, c b ∈ w938147 v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ w589832 v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ w589832 v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, v986020]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, w349986, smul_add,
      smul_smul, smul_smul, ← w121886]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (w660328 v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact w129853 v F b hκ
    · refine mul_mem (w660328 v F (Nat.zero_le _) (hc b)) ?_
      rwa [show m + 1 - (n + 1) = m - n by omega]
  | zero =>
    rw [LinearMap.comp_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [LinearMap.comp_neg]
    exact neg_mem hx

private theorem w455718 {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (v333374 fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • w298223 v c ∈
      w589832 v F m
  | 0, c, _ => by
    convert (w589832 v F 0).zero_mem
    ext x
    simp [w298223, w142392]
  | m + 1, c, hc => by
    have h1 := w705006 v F (c 0) (fun b => w935975 v F (hc 0 b))
      (w455718 hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, w576692] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (v333374 (v ∘ a) : K →ₗ[ℚ] K)) ∈
          w589832 v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (w660328 v F (Nat.zero_le _) (w935975 v F (hc 0 b)))
        (w129853 v F b (mul_mem (w935975 v F hh) ?_))
      exact prod_mem fun j _ => w935975 v F (hc _ _)
    have hw : (v333374 fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          v333374 fun j : Fin m => ∑ b, c j.succ b • v b :=
      w177913 _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem w628899 {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    w298223 v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * v333374 (v ∘ a) x := by
  rw [w298223, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem w564048 {τ : Type} [Fintype τ] (z : v294081 K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : w938147 v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, v333374 (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (v333374 (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ w589832 v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (w660328 v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [v939105 z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (v333374 (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (v333374 (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [v767216]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [v854966 z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [v286949 z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem w144570 : w219670 := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, v333374 (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : w938147 v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have w262255 : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [w142392] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, v333374 (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have w800715 := w564048 v F z x y hS (fun n hn => hxA n hn.le) hy
    (w455718 v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have w147219 : h ∈ z.A := w262255 h (Set.mem_insert h _)
  have w970366 : ∀ j b, c j b ∈ z.A := fun j b => w262255 _ (Or.inr ⟨(j, b), rfl⟩)
  have w239323 : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => w970366 _ _
  have w569935 : ∀ l, w298223 v c (x l) ∈ z.A := fun l => by
    rw [w628899]
    exact sum_mem fun a _ => mul_mem (w239323 a) (hxA m le_rfl a l)
  have w096062 : ∀ l, z.val (w298223 v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (v333374 (v ∘ a) (x l)) := fun l => by
    rw [w628899]
    rw [v082918 z _ _ fun a _ => mul_mem (w239323 a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [v939105 z (w239323 a) (hxA m le_rfl a l), w427006 z _ _ fun j _ => w970366 _ _]
  have hsplit : ∀ l, (v333374 fun j => ∑ b, c j b • v b) (h * x l) =
      ((v333374 fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • w298223 v c) (x l) +
        h * w298223 v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((v333374 fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((v333374 fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • w298223 v c) (x l)) + ∑ l, y l * (z.val h * z.val (w298223 v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, v854966 z (w800715.1 l) (mul_mem w147219 (w569935 l)), v939105 z w147219 (w569935 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (v333374 (v ∘ a) (x l)) := by
        rw [w800715.2, zero_add]
        simp_rw [w096062, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end w439130.V.w214750.w772755
