import P.M35156
import P.M57438
import P.M21989
import P.M34072

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix w581521 w581521.L w581521.w234091 w581521.w234091.w544874 w581521.w234091.w236753
open w810138 (v460876 w300491 w613553 w238469 w467740 w499241)

section
variable {E F : w063846} {α : Matrix (Fin F.n) (Fin E.n) ℚ} {U : w508236 E.n} {y : w295602 E.n ℝ} {z : w295602 F.n ℝ}
structure w725258 (E F : w063846) (α : Matrix (Fin F.n) (Fin E.n) ℚ) : Prop where
  inj : Function.Injective (w343542 α).mulVecLin
  w059037 : ∀ a b, α *ᵥ (ad E.L ℚ a *ᵥ b) = ad F.L ℚ (α *ᵥ a) *ᵥ (α *ᵥ b)
variable (h : w725258 E F α)
include h
theorem w725258.v509008 : w343542 α *ᵥ y ∈ w398963 (U.map α.mulVecLin) ↔ y ∈ w398963 U := by
  rw [w211200]
  exact ⟨fun ⟨_, a, e⟩ => h.inj e ▸ a, fun a => ⟨y, a, rfl⟩⟩
theorem w725258.v121055 : F.Sub (U.map α.mulVecLin) ↔ E.Sub U :=
  ⟨fun s a u b v => by
    rw [← w619814, ← h.v509008, w506176, w619814, h.w059037]
    exact s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩, by
    rintro s _ ⟨a, u, rfl⟩ _ ⟨b, v, rfl⟩
    exact ⟨_, s a u b v, h.w059037 a b⟩⟩
variable (r : ∀ w, ad F.L ℝ z *ᵥ (w343542 α *ᵥ w) = w343542 α *ᵥ (ad E.L ℝ y *ᵥ w)) (hz : z ∈ F.X)
include r hz
theorem w725258.w831843 (o : E.w496948 U y) : F.w496948 (U.map α.mulVecLin) z := ⟨hz, h.v121055.2 o.2.1, by
  rintro _ ⟨a, u, rfl⟩
  rw [mulVecLin_apply, ← w506176, r]
  exact h.v509008.2 (o.2.2 a u)⟩
theorem w725258.w457948 : F.w457948 (U.map α.mulVecLin) z = E.w457948 U y := by
  have : w398963 (U.map α.mulVecLin) ⊓ F.pp z = (w398963 U ⊓ E.pp y).map (w343542 α).mulVecLin := by
    rw [w211200]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨w, a, rfl⟩, b⟩
      refine ⟨w, ⟨a, -(ad E.L ℝ y *ᵥ w), h.inj ?_⟩, rfl⟩
      have := w769347 hz b
      rw [mulVecLin_apply, r, r] at this
      simp only [mulVecLin_apply, mulVec_neg, this, neg_neg]
    · rintro _ ⟨_, ⟨a, w, rfl⟩, rfl⟩
      exact ⟨⟨_, a, rfl⟩, _, r w⟩
  rw [w063846.w457948, this, ← (Submodule.equivMapOfInjective _ h.inj _).finrank_eq]
  rfl
end

variable {g : ℕ}
section
variable {R : Type} [CommRing R]
variable (R g) in
def w603763 : (v460876 g R × v460876 g R) →ₐ[R] v460876 (g + g) R := (reindexAlgEquiv R R (w228282.w694113 g g)).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
theorem w371625 (p : v460876 g R × v460876 g R) : w603763 g R p = reindex (w228282.w694113 g g) (w228282.w694113 g g) (fromBlocks p.1 0 0 p.2) := rfl
theorem w692888 {A : v460876 (g + g) R} {p : v460876 g R × v460876 g R}
    (h : ∀ u v, A (w228282.w694113 g g u) (w228282.w694113 g g v) = fromBlocks p.1 0 0 p.2 u v) : A = w603763 g R p :=
  Matrix.ext fun a b => by rw [w371625, reindex_apply, submatrix_apply, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
theorem w170235 : Function.Injective (w603763 g R) := fun _ _ h =>
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  Prod.ext this.1 this.2.2.2
theorem w888700 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A B : v460876 g R) :
    (w603763 g R (A, B)).map f = w603763 g S (A.map f, B.map f) := by
  simp only [w371625, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h]
theorem w928755 (A B : v460876 g R) : (w603763 g R (A, B))ᵀ = w603763 g R (Aᵀ, Bᵀ) := by
  simp only [w371625, transpose_reindex, fromBlocks_transpose, transpose_zero]
theorem w569254 : J (Fin (g + g)) R = w603763 g R (J (Fin g) R, J (Fin g) R) := w692888 fun u v => by
  rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
    simp [w228282.w694113, Matrix.J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
theorem w869669 {A B : v460876 g R} (a : w238469 A) (b : w238469 B) : w238469 (w603763 g R (A, B)) := by
  rw [w238469, w569254, w928755, ← map_mul, ← map_mul, ← map_add, ← map_zero (w603763 g R)]
  exact congrArg _ (Prod.ext a b)
theorem w872376 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (c : Fin n → v460876 g ℤ) (c' : Fin n' → v460876 g ℤ) (x : w295602 n R) (x' : w295602 n' R) :
    v153280 R (w426023 e c c') (w426023 e x x') = v153280 R c x + v153280 R c' x' := by
  simp only [w845736, ← e.sum_comp, w932835, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
end
theorem w122454 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) (γ : w473129 n) (δ : w473129 n') (x : w295602 n ℚ) (x' : w295602 n' ℚ) :
    w430843 (v908891 e γ δ) *ᵥ w426023 e x x' = w426023 e (w430843 γ *ᵥ x) (w430843 δ *ᵥ x') := by rw [w430843, w957479, w150287]; rfl

variable {B B' : w892357 g} {B₂ : w892357 (g + g)} {E₂ : w063846} (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n)
  (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (b : Fin B.w878712.n → v460876 g ℤ) (b' : Fin B'.w878712.n → v460876 g ℤ) (b₂ : Fin B₂.w878712.n → v460876 (g + g) ℤ)
structure w779333 (Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ) : Prop where
  (p : w028215 e) (p₂ : w028215 e₂) (m : w558391 B.w878712 b B.π) (m' : w558391 B'.w878712 b' B'.π) (m₂ : w558391 B₂.w878712 b₂ B₂.π)
  ex : ∀ (R : Type) [CommRing R] a d a' d', ∃ s, Λ.map (Int.cast : ℤ → R) *ᵥ w426023 e₂ (w426023 B.e a d) (w426023 B'.e a' d') =
    w426023 B₂.e s (w426023 e d d') ∧ v153280 R b₂ s = w603763 g R (v153280 R b a, v153280 R b' a')
variable {e e₂ b b' b₂}
theorem w688832 (p : w028215 e) (p₂ : w028215 e₂) (m : w558391 B.w878712 b B.π) (m' : w558391 B'.w878712 b' B'.π) (m₂ : w558391 B₂.w878712 b₂ B₂.π) :
    ∃ Λ, w779333 e e₂ b b' b₂ Λ := by
  have z : ∀ n, w238469 (0 : v460876 n ℤ) := fun n => (w660852 n ℤ).zero_mem
  choose u hu using fun i => m₂.w020667 (w426023 e₂ (w426023 B.e (fun i => w603763 g ℤ (b i, 0)) 0) (w426023 B'.e (fun i => w603763 g ℤ (0, b' i)) 0) i) (by
    obtain ⟨i | i, rfl⟩ := e₂.surjective i
    · obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> rw [w932835, Sum.elim_inl, w932835]
      exacts [w869669 (m.sp i) (z _), z _]
    · obtain ⟨i | i, rfl⟩ := B'.e.surjective i <;> rw [w932835, Sum.elim_inr, w932835]
      exacts [w869669 (z _) (m'.sp i), z _])
  refine ⟨Matrix.of (w426023 B₂.e (fun i k => u k i) (w426023 e (fun i => Pi.single (e₂ (.inl (B.e (.inr i)))) 1)
    fun i => Pi.single (e₂ (.inr (B'.e (.inr i)))) 1)), p, p₂, m, m', m₂, fun R _ a d a' d' => ?_⟩
  generalize hw : w426023 e₂ (w426023 B.e a d) (w426023 B'.e a' d') = w
  refine ⟨∑ k, w k • (Int.castRingHom R ∘ u k), (w626122 _ _ fun v : w295602 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
    ((w584070 _ _ _ _).2 ⟨funext fun i => by simp [dotProduct, mul_comm], (w626122 _ _ fun v : w295602 E₂.n ℤ => (fun j => (v j : R)) ⬝ᵥ w).trans
      ((w584070 _ _ _ _).2 ⟨funext fun i => ?_, funext fun i => ?_⟩)⟩), ?_⟩
  · simp [dotProduct, Pi.single_apply, ← hw, w932835]
  · simp [dotProduct, Pi.single_apply, ← hw, w932835]
  · simp only [map_sum, map_smul, ← w230028, hu]
    refine (w845736 w).symm.trans ?_
    rw [← hw, w872376, w872376, w872376]
    simp only [w845736, w888700 (Int.cast : ℤ → R) Int.cast_zero, Pi.zero_apply, Matrix.map_zero (Int.cast : ℤ → R) Int.cast_zero, smul_zero, Finset.sum_const_zero,
      add_zero, ← map_smul, ← map_sum, ← map_add]
    exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem w069986 {R : Type} (w : w295602 E₂.n R) : ∃ a d a' d', w = w426023 e₂ (w426023 B.e a d) (w426023 B'.e a' d') := by
  obtain ⟨u, v, rfl⟩ := w133794 e₂ w
  obtain ⟨a, d, rfl⟩ := w133794 B.e u
  obtain ⟨a', d', rfl⟩ := w133794 B'.e v
  exact ⟨a, d, a', d', rfl⟩
variable {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem w439373 {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) : w343542 (A.map (Int.cast : ℤ → ℚ)) = A.map (Int.cast : ℤ → ℝ) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
variable (h : w779333 e e₂ b b' b₂ Λ)
include h
section
variable {R : Type} [Field R] [CharZero R]
theorem w779333.iff {a d a' d' s t} : Λ.map (Int.cast : ℤ → R) *ᵥ w426023 e₂ (w426023 B.e a d) (w426023 B'.e a' d') = w426023 B₂.e s t ↔
    v153280 R b₂ s = w603763 g R (v153280 R b a, v153280 R b' a') ∧ t = w426023 e d d' := by
  obtain ⟨s', u, v⟩ := h.ex R a d a' d'
  rw [u, ← v, w584070, h.m₂.w843041.eq_iff, eq_comm, eq_comm (a := t)]
theorem w779333.inj : Function.Injective (Λ.map (Int.cast : ℤ → R)).mulVecLin := (injective_iff_map_eq_zero _).2 fun w z => by
  obtain ⟨a, d, a', d', rfl⟩ := w069986 (e₂ := e₂) w
  obtain ⟨u, v⟩ := h.iff.1 (z.trans w910076.symm)
  have u := w170235 ((map_zero (w603763 g R)).trans ((map_zero _).symm.trans u))
  obtain ⟨rfl, rfl⟩ := (w584070 _ _ _ _).1 (w910076.trans v)
  rw [← h.m.w843041 ((map_zero _).trans (congrArg Prod.fst u)), ← h.m'.w843041 ((map_zero _).trans (congrArg Prod.snd u)), w910076, w910076,
    w910076]
theorem w779333.w059037 (v w : w295602 E₂.n R) : Λ.map (Int.cast : ℤ → R) *ᵥ (ad E₂.L R v *ᵥ w) =
    ad B₂.E.L R (Λ.map Int.cast *ᵥ v) *ᵥ (Λ.map Int.cast *ᵥ w) := by
  obtain ⟨a, d, a', d', rfl⟩ := w069986 (e₂ := e₂) v
  obtain ⟨c, f, c', f', rfl⟩ := w069986 (e₂ := e₂) w
  obtain ⟨s, u, v⟩ := h.ex R a d a' d'
  obtain ⟨t, u', v'⟩ := h.ex R c f c' f'
  rw [u, u', w936440 h.p₂, w936440 B.w938532, w936440 B'.w938532, w936440 B₂.w938532, h.iff, h.m₂.w059037, h.m.w059037, h.m'.w059037, v, v', ← map_mul, ← map_mul,
    ← map_sub]
  exact ⟨rfl, w936440 h.p ..⟩
end
theorem w779333.w779527 : w725258 E₂ B₂.E (Λ.map Int.cast) := ⟨by rw [w439373]; exact h.inj, h.w059037⟩
theorem w779333.v905798 (l1 : w810138.v804937) (w079641 : w810138.v972529) (lv : F.w249175) {γ} (m : γ ∈ E₂.w499190 3) : ∃ η, w581521.w323984 B₂.E.L B₂.E.y₀ η ∧
    ∀ w, w430843 η *ᵥ (Λ.map Int.cast *ᵥ w) = Λ.map Int.cast *ᵥ (w430843 γ *ᵥ w) := by
  obtain ⟨_, u, _, u', rfl⟩ := (w005403 h.p₂ lv dvd_rfl γ).1 m
  obtain ⟨α, v, δ, t, rfl⟩ := (w005403 B.w938532 lv dvd_rfl _).1 u
  obtain ⟨α', v', δ', t', rfl⟩ := (w005403 B'.w938532 lv dvd_rfl _).1 u'
  obtain ⟨β, q⟩ := h.m.w217802 w079641 l1 (((lv _ 3).1 _).1 v).1
  obtain ⟨β', q'⟩ := h.m'.w217802 w079641 l1 (((lv _ 3).1 _).1 v').1
  let β₂ : w467740 (g + g) := ⟨w603763 g ℤ (β.1, β'.1), by
    rw [SymplecticGroup.mem_iff, w569254, w928755, ← map_mul, ← map_mul]
    exact congrArg _ (Prod.ext β.2 β'.2)⟩
  obtain ⟨α₂, s, q₂⟩ := h.m₂.w508400 w079641 β₂
  refine ⟨v908891 B₂.e α₂ (v908891 e δ δ'), (w825361 B₂.w938532 _ _).2 ⟨s, (w825361 h.p _ _).2
    ⟨(((lv _ 3).1 _).1 t).1, (((lv _ 3).1 _).1 t').1⟩⟩, fun w => ?_⟩
  obtain ⟨a, d, a', d', rfl⟩ := w069986 (e₂ := e₂) w
  obtain ⟨c, k, k'⟩ := h.ex ℚ a d a' d'
  have i : β₂.1.map (Int.castRingHom ℚ) * β₂⁻¹.1.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul, w810138.w047994.w842521]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  simp only [k, w122454]
  refine (h.iff.2 ⟨v745273 i ((q₂.map (Int.castRingHom ℚ) c).symm.trans ?_), rfl⟩).symm
  rw [k', show β₂.1.map (Int.castRingHom ℚ) = _ from w888700 _ (map_zero _) _ _, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (q.map (Int.castRingHom ℚ) a) (q'.map (Int.castRingHom ℚ) a'))
end w175273.T
