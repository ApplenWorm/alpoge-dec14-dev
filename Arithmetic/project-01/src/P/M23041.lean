import P.M67783

noncomputable section
namespace w439130.w078010.w044297
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w439130.V.v748001 (w714333)
open w357961.w080701 (w702044)

namespace v999155
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : v999155 p α β κ)

private abbrev w083519 : Option α → WittVector p D.Field := fun o => o.elim D.w849071 D.w937253

private theorem v735193 (b : ℝ) : D.v814383 b = w714333 p (w702044 p) D.n (w083519 D) b := rfl

theorem v199028 {a b : ℝ} (h : a ≤ b) : D.v814383 a ≤ D.v814383 b :=
  (D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)).1 h

theorem w913935 : (1 : D.Field) ∈ D.v814383 0 :=
  (D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)).2.1

theorem w775845 (a b : ℝ) : D.v814383 a * D.v814383 b ≤ D.v814383 (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)).2.2.1 a b y z hy hz

section w130144
open w439130.V.v748001 (w130144)
variable {η S : Type} [CommRing S] [Algebra (w702044 p) S] {x : η → WittVector p S}

private theorem w205470 {c c' : ℝ} {a : WittVector p S} (h : w130144 p (w702044 p) D.n x c a) (hc : c ≤ c') :
    w130144 p (w702044 p) D.n x c' a := fun j hj =>
  (D.w953084 p (w702044 p) D.n η S x).1 (by gcongr) (h j hj)

private theorem w545328 (w : WittVector p (w702044 p)) :
    w130144 p (w702044 p) D.n x 0 (WittVector.map (algebraMap (w702044 p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.w953084 p (w702044 p) D.n η S x).2.1

private theorem w174894 {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, w130144 p (w702044 p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : w130144 p (w702044 p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.w953084 p (w702044 p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem w041916 {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, w130144 p (w702044 p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (v608917 p)) (hP : P.totalDegree ≤ M) :
    w130144 p (w702044 p) D.n x M (w092630 p (w702044 p) y P) := by
  have L := D.w953084 p (w702044 p) D.n η S x
  rw [w092630, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (w130144 p (w702044 p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (w205470 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have w795580 : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast w545328 D (P.coeff d)) (w174894 D y hy d Finset.univ)
  exact w205470 D this (by exact_mod_cast (zero_add _).le.trans w795580)

end w130144

open w439130.V.v748001 (w130144) in
theorem w688276 {b : ℕ} {A : w007973 (w702044 p) D.n (α ⊕ β)} (hA : A ∈ w271546 p _ (w702044 p) 1 b) :
    D.w032541 A ∈ D.v814383 ((D.N + 1) * b : ℕ) := by
  have L := D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)
  have w559697 : ∀ a, w130144 p (w702044 p) D.n (w083519 D) 1 (D.w937253 a) := fun a => L.2.2.2.1 (some a)
  have w167635 : ∀ l, w130144 p (w702044 p) D.n (w083519 D) (D.N + 1 : ℕ) (D.v779970 l) := by
    rintro (a | l)
    · exact w205470 D (w559697 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (w041916 D D.w937253 w559697 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.v779970 (D.N + 1) b w167635 (Submodule.mem_map_of_mem hA)
  rw [v735193, Nat.cast_mul]
  exact h

open w439130.V.v748001 (w130144) in
theorem w080048 : D.v064536 ≤ D.v814383 (D.N * D.k : ℕ) := by
  have L := D.w953084 p (w702044 p) D.n (Option α) D.Field (w083519 D)
  have hr : ∀ i, w130144 p (w702044 p) D.n (w083519 D) D.N (w092630 p (w702044 p) D.w937253 (D.ρ i)) := fun i =>
    w041916 D D.w937253 (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.w462804 i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [v735193]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem w968919 {ι S S' : Type} [CommRing S] [Algebra (w702044 p) S] [CommRing S'] [Algebra (w702044 p) S']
    (f : S →ₐ[w702044 p] S') (z : w300491 p ι S) (Q : w007973 (w702044 p) D.n ι) :
    f (ev (w702044 p) _ z Q) = ev (w702044 p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem w656950 {σ S S' : Type} [CommRing S] [Algebra (w702044 p) S] [CommRing S'] [Algebra (w702044 p) S']
    (f : S →ₐ[w702044 p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (v608917 p)) :
    WittVector.map f.toRingHom (w092630 p (w702044 p) z P) =
      w092630 p (w702044 p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold w092630
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open w439130.V.v748001 (w130144) in
theorem w131308 {y : D.Field} (hy : y ∈ D.v064536) (hk : D.k ≤ D.k') :
    ∃ Z : w007973 (w702044 p) D.n α, Z ∈ w271546 p _ (w702044 p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.w799342 Z ∈ D.w175660 := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : w300491 p κ (w007973 (w702044 p) D.n α) := fun i => w092630 p (w702044 p) (w317477 p _ (w702044 p)) (D.ρ i) with hr
  refine ⟨ev (w702044 p) _ r G, ?_, ?_, ?_⟩
  · have L := D.w953084 p (w702044 p) D.n α (w007973 (w702044 p) D.n α) (w317477 p _ (w702044 p))
    have w660186 : ∀ i, w130144 p (w702044 p) D.n (w317477 p _ (w702044 p)) D.N (r i) := fun i =>
      w041916 D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.w462804 i)
    obtain ⟨Z, w512847, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k w660186 (Submodule.mem_map_of_mem hG.2)
    have w681963 : ev (w702044 p) _ r G = Z := by simpa [w323136] using he.symm
    rw [w681963, Nat.cast_mul]
    exact w512847
  · have h := w968919 D (IsScalarTower.toAlgHom (w702044 p) (w007973 (w702044 p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (w702044 p) _ _ G = ev (w702044 p) _ (fun i => w092630 p (w702044 p) D.w937253 (D.ρ i)) G
    congr 2
    funext i
    exact w656950 _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have w376249 : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have w214820 : ∀ i, w439130.w966260.Core.w647678 D.n (WittVector.map (pull p (w702044 p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.v919740 (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, v919740, w902689, w092630, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact w439130.V.v801307.w468141.w003238 D.n _ id (D.ρ i)
    have h := (D.w572395 _ hinj).2.2.2.2 _ r D.v919740 D.k w376249 w214820
    exact w439130.w966260.w249689.w304678 hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end v999155
end w439130.w078010.w044297
