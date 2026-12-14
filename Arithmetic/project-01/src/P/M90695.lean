import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M62452
import P.M63081

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K w123946 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}

theorem w374449 {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k) (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem w977015 {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (w573381 : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← w573381, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def w296092 : (Fin g → ℚ) →+ Fin g → ℂ := (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def w159983 : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

theorem w456249 (u : Fin g → ℚ) (i) : w296092 u i = u i := rfl

theorem w935273 (u : Fin g → ℤ) (i) : w159983 u i = u i := rfl

theorem w855213 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    w296092 (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ w296092 u := by
  funext i
  simp [w456249, mulVec, dotProduct]

theorem w970442 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    w159983 (A *ᵥ u) = A.map (↑) *ᵥ w159983 u := by
  funext i
  simp [w935273, mulVec, dotProduct]

theorem w798183 (h : w421579 Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m → Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (w067924 : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m → w811617 (Fin g)) (τ : w811617 (Fin g))
    (hτ : r • τ = ∑ i, w398963 (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, w385834 Ω (v382633 (a i - w398963 (S i) τ)) =
      ∑ b : w529675 (Fin g) r, ex (w419095 (w837989 b) (r • τ) : ℚ) * ∏ i, w385834 Ω (v382633 (a i + w398963 (S i) (w837989 b))) := by
  have := NeZero.mk hr
  have w575353 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have w588642 : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have w975141 : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, w975141, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, w975141, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have w775305 : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, w973231.v401834 Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, w973231.v401834 Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := w977015 Ω A A (fun i u v => by
      rw [w374449, mulVec_mulVec, mulVec_mulVec, w067924]; rfl) s₁ hu hu
    have o := fun {u μ} hu => w977015 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [w374449, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [w973231.v401834, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => w296092 (a i).1
  let y : Fin m → Fin g → ℂ := fun i => w296092 (a i).2
  have hx : (r : ℂ) • w296092 τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => w296092 z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, w398963, w855213,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • w296092 τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => w296092 z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, w398963, w855213,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => ex (∑ i, w973231.v401834 Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, w159983 (W L) = ∑ i, A i *ᵥ w159983 (L i) := fun L => by
    simp only [W, map_sum, w970442, A]
  have pt : ∀ a : Fin m → w811617 (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      ex (∑ i, w973231.v401834 Ω (w159983 (L i) + w296092 (a i).1) (w296092 (a i).2) (w296092 (a i).1)))
      (∏ i, w385834 Ω (v382633 (a i))) := w973231.w232541 h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => w159983 (L i) - A i *ᵥ (r : ℂ)⁻¹ • w159983 (W L))
      (∏ i, w385834 Ω (v382633 (a i - w398963 (S i) τ))) := by
    refine (pt fun i => a i - w398963 (S i) τ).congr_fun fun L => congrArg ex ?_
    rw [← w775305 (μ := w296092 τ.1 - (r : ℂ)⁻¹ • w159983 (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, w398963, w855213, mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ w575353, mul_assoc, mul_inv_cancel₀ w575353]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : w529675 (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      ex (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => w159983 (K i) + A i *ᵥ β b.1)
      (ex (w419095 (w837989 b) (r • τ) : ℚ) * ∏ i, w385834 Ω (v382633 (a i + w398963 (S i) (w837989 b)))) := fun b => by
    refine ((pt fun i => a i + w398963 (S i) (w837989 b)).mul_left _).congr_fun fun K => ?_
    rw [← w340837, ← w340837]
    congr 1
    have b₁ : w296092 (w837989 b).1 = β b.1 := funext fun j => by simp [w456249, w837989, β]
    have b₂ : w296092 (w837989 b).2 = β b.2 := funext fun j => by simp [w456249, w837989, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (w159983 (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, w935273]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((w419095 (w837989 b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ w296092 τ.2 - r * w296092 τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [w419095, dotProduct, Finset.mul_sum, w456249, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * w296092 τ.1 ⬝ᵥ β b.2 := by
      simp only [← w374449]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ w296092 τ.2 := by
      simp only [w374449]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [w374449]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, w159983 (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = w159983 (W K) ⬝ᵥ β b.2 := by
      simp only [← w374449]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, w398963, w855213, b₁, b₂, c₁, c₂, w588642]
    change _ = _ + ∑ i, w973231.v401834 Ω (w159983 (K i) + (x i + A i *ᵥ β b.1)) (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, w159983 (K i) + (x i + A i *ᵥ β b.1) = w159983 (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, w973231.v401834, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have w989068 : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have w527557 : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, w989068]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := w527557 L j
      rw [e, w527557, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    ex (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => w159983 (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i, w385834 Ω (v382633 (a i - w398963 (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, w973231.w203552 hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [w989068, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, w973231.w203552 hr]
      rw [if_pos fun j => ⟨_, w527557 L j⟩]
      congr 2
      funext i
      simp only [J, map_add, w970442]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, w935273, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem w606441 (a : w811617 (Fin g)) : w398963 1 a = a := by
  simp [w398963]

end w239205.T
