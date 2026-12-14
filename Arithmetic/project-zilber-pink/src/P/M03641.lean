import P.M23170
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : v574918 l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : w427199 n R} {y h d : w295602 n R} {k : ℕ}

variable (H R) in
def w617979 (S : Set (Fin l → ℤ)) : Submodule R (w295602 n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def w646443 (S : Set (Fin l → ℤ)) : Submonoid (w427199 n R) where
  carrier := {g | ∀ y ∈ w617979 H R S, g *ᵥ y ∈ w617979 H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem w127874 {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ w617979 H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem w657437 (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ w617979 H R S) : g *ᵥ y ∈ w617979 H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem w992252 : g ∈ w646443 H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (w127874 f) a c, fun e _ => w657437 e⟩
theorem w294660 (hg : g ∈ w681938 H R S) (hy : y ∈ w617979 H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ w617979 H R S'' :=
  w657437 (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem w376211 (S) (y : w295602 n R) : ∃ v ∈ w617979 H R S, v - y ∈ w617979 H R Sᶜ ∧ ∀ S', y ∈ w617979 H R S' → v ∈ w617979 H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem w428060 (a : y ∈ w617979 H R S) (b : y ∈ w617979 H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def w912200 (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def w915899 (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem w679883 (hg : g ∈ w681938 H R (w915899 ν)) : g ∈ w646443 H R (w912200 ν) ∧ g ∈ w646443 H R (w912200 (-ν))ᶜ :=
  ⟨fun _ a => w294660 hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => w294660 hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [w912200, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem w161820.w140362 (γ : w161820 H R) {A : Subring R} (hu : u ∈ w938593 H Λ A ν) : u ∈ w681938 H R (w915899 ν) := (γ.w387128 (fun _ _ a => a.2.le) hu).2

theorem w392221 (hy : y ∈ w617979 H R S) {a} (e : -H.wt a ∉ S) : (w825663 H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), w891079]
  exact Finset.sum_eq_zero fun b _ => w680974 (S'' := {0}ᶜ) (w911262 (S := {H.wt a}) rfl) (w257354 hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem w161820.w065835 (γ : w161820 H R) (hm : w954675 H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ w646443 H R S') : g ∈ w646443 H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := w376211 (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.w825663) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact w392221 v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, w392221 v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.w825663 e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (w392221 hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (w127874 ((s _).2 f)) b c) _

theorem w161820.w342103 (γ : w161820 H R) (hy : y ∈ w617979 H R (v836415 Λ ν k)) : ∃ u ∈ w938593 H Λ ⊤ ν, u - 1 - ad H.L R y ∈ w681938 H R (v836415 Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ v836415 Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ v836415 Λ ν 0 := by simp [s]
  have := (γ.w563512 hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : w295602 n R) = 1 by simp [F, v757584], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← w819044] at this
  exact ⟨_, γ.w171840.2 (γ.w040839 hS h1 y).1, this⟩
theorem w161820.w358394 (γ : w161820 H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ w617979 H R {0}) (hu : ∀ a, H.wt a ∈ v836415 Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ w617979 H R (v836415 Λ ν 0)) : ∃ u ∈ w938593 H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ w938593 H Λ ⊤ ν, u *ᵥ y - h ∈ w617979 H R (v836415 Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, w780697⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at w780697
      obtain ⟨t, t1, t2⟩ := γ.w342103 (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (w780697 a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (w294660 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (w294660 (γ.w171840.1 t1).2 w780697 fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ v836415 Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), w605519, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ v836415 Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, w780697 a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem w753623.v675756 (γ : w753623 H R) : ∃ h d : w295602 n R, ad H.L R h = diagonal d ∧ h ∈ w617979 H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.v668078 (w390409 fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, v201174, dotProduct], fun _ => γ.v928440 (e ▸ w512823 _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.w739279.w672810 f
  have := hμ a b fun t => by have := c.w367541; rw [← t, c.two] at this; omega
  rw [c.v480196, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem w753623.v791119 (γ : w753623 H R) (hm : w954675 H.L g) (e : g * g' = 1) (hs : g ∈ w681938 H R Λ)
    (w020667 : ∀ v, ∃ y ∈ w617979 H R (w912200 ν)ᶜ, g *ᵥ y - v ∈ w617979 H R (w912200 ν)) (inj : ∀ y ∈ w617979 H R (w912200 ν)ᶜ, g *ᵥ y ∈ w617979 H R (w912200 ν) → y = 0) :
    ∃ u ∈ w938593 H Λ ⊤ ν, ∃ u' ∈ w938593 H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ w646443 H R (w912200 ν)ᶜ ∧ g' * u' ∈ w646443 H R (w912200 ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.v675756
  obtain ⟨w253539, a1, a2⟩ := w020667 h
  obtain ⟨y, w747348, w583709, w462446⟩ := w376211 (H := H) Λ w253539
  obtain ⟨u, u1, w780697⟩ := γ.w358394 (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (w123341 f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y w253539, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact w294660 (S'' := (Λ : Set _)ᶜ) hs w583709 (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, w294660 hs w747348 (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', w991243, u4, w801816⟩ := γ.w340419 u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', w801816, one_mul, mul_eq_one_comm.1 e]
  have w109289 : ∀ y ∈ w617979 H R (w912200 ν)ᶜ, (u * g) *ᵥ y ∈ w617979 H R (w912200 ν) → y = 0 := fun y a b => inj y a (by
    have := (w679883 (γ.w140362 w991243)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, w801816, one_mul] at this)
  have k : g' * u' ∈ w646443 H R (w912200 ν)ᶜ := w992252.2 fun a b p q => by
    obtain ⟨z, w617143, w020316⟩ := w020667 (u' *ᵥ Pi.single b 1)
    replace w020316 := (w679883 (γ.w140362 u1)).1 _ w020316
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at w020316
    have w209388 : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : w295602 n R) s := fun s => by
      rw [mulVec_sub, ((γ.w171840.1 u1).1.mul hm).w059037, ← mulVec_mulVec y, w780697, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [w109289 _ (sub_mem (w294660 (w257354 (w462446 _ a1)) w617143 fun v p w q => by
      simp only [w912200, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ w617143))
      fun s f => by rw [w209388, w020316 s f, mul_zero], mulVec_zero] at w209388
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (w428060 w020316 fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (w209388 s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [w617143 a p] using (congrFun this a).symm
  refine ⟨u, u1, u', w991243, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := w376211 (H := H) (w912200 ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (w109289 _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (w912200 ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem w995779 (f : Fin n → R) (e : ∀ b, H.wt b ∈ w912200 (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [w912200] using b.2), add_zero]
theorem o097893 {v : Fin l → ℤ} : v ∉ w912200 (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [w912200]
theorem w075229 (e : g ∈ w646443 H R (w912200 (-ν)) ∨ g' ∈ w646443 H R (w912200 (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => w995779 _ fun c f => e.elim (fun e => mul_eq_zero_of_left (w992252.1 e _ _ (o097893.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (w992252.1 e _ _ (not_not.2 f) (o097893.2 b.2)))
theorem w881717 : lead H ν (1 : w427199 n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem w952275 (e : g * g' = 1) (f : g ∈ w646443 H R (w912200 (-ν)) ∨ g ∈ w646443 H R (w912200 (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← w075229 (Or.inl f), e, w881717]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← w075229 (Or.inr f), mul_eq_one_comm.1 e, w881717])
theorem w765631 {R' : Type} [CommRing R'] (φ : R →+* R') (g : w427199 n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem w753623.w641148 (γ : w753623 H R) (hm : w954675 H.L g) (e : g * g' = 1) (hs : g ∈ w681938 H R Λ) (hs' : g' ∈ w681938 H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ w938593 H Λ ⊤ (-ν), ∃ u' ∈ w938593 H Λ ⊤ ν, ∃ m, Lie.v298013 H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have w079641 : ∀ y ∈ w617979 H R (w912200 (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => w995779 _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', w780697, w991243, w456038, w475049⟩ := γ.v791119 (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ w617979 H R (w912200 (-ν))ᶜ := fun b f => dif_neg (mt o097893.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((w079641 _ p ⟨a, o097893.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => w428060 (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← w079641 y p, mulVec_zero]; exact q b (o097893.2 b.2))) ⟨a, o097893.1 f⟩) p
  have m1 := (γ.w171840.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, w991243]
  have e2 := mul_eq_one_comm.1 e1
  have w303567 := γ.w065835 (S := w912200 ν) m1 e1 (by simp [w912200]) w475049
  have w824431 := γ.w065835 (S := w912200 ν) (m1.v308409 e1) e2 (by simp [w912200]) w456038
  obtain ⟨w, w247127, w', w187560, w850106, w353047, w629055⟩ := γ.v791119 (ν := ν) (Λ := Λ) (m1.v308409 e1) e2
    (w680974 hs' (γ.w484050 (w828747 w780697)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := w376211 (H := H) (w912200 ν)ᶜ ((u * g) *ᵥ v)
      have := w824431 _ (compl_compl (w912200 ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => w428060 (by have := w303567 _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have w066881 := m1.mul (γ.w171840.1 w187560).1
  have w392929 := mul_eq_one_comm.1 w850106
  have w694113 : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', w392929, one_mul, e1]
  refine ⟨u', w780697, w, w247127, _, ⟨IsUnit.of_mul_eq_one _ w694113, w066881⟩, by
    rw [mul_assoc, mul_assoc, w392929, mul_one, ← mul_assoc, mul_eq_one_comm.1 w991243, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ w646443 H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (w992252.1 k a b c p) : H.wt a ∈ S)
  have w087246 := q w629055
  have w105579 := q (γ.w065835 (S := w912200 (-ν)) w066881 w694113 (by simp [w912200]) w353047)
  have w358612 := q (mul_mem w303567 (w679883 (γ.w140362 w187560)).1)
  have w862949 := q (mul_mem w456038 (w679883 (γ.w140362 w187560)).2)
  simp only [w912200, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at w087246 w105579 w358612 w862949
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (w358612 c)]
theorem w161820.w765248 (γ : w161820 H R) {A : Subring R} {u' m : w427199 n R} (hu : u ∈ w938593 H Λ A (-ν)) (hu' : u' ∈ w938593 H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have w456038 := (w679883 (γ.w140362 hu)).1
  have w475049 := (w679883 (γ.w140362 hu')).2
  rw [w075229 (Or.inr w475049), w075229 (Or.inl w456038)]
  exact ((w952275 (γ.w340419 hu).choose_spec.2.1 (Or.inl w456038)).mul (w952275 hm.exists_right_inv.choose_spec (Or.inl
    (w992252.2 fun a b p q => e a b fun t => (o097893.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [w912200] using q)))))))).mul (w952275 (γ.w340419 hu').choose_spec.2.1 (Or.inr w475049))

theorem w880445 (hy : y ∈ w617979 H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.w506135 i b f)
  simp [show H.L.c i a b = 0 by simpa [w689330, e] using (congrFun hz a).symm]
theorem w161820.w819132 (γ : w161820 H R) (hu : u ∈ w938593 H Λ ⊤ ν) (hy : y ∈ w617979 H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using w294660 (γ.w171840.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => w123341 c e
theorem w753623.w602365 (γ : w753623 H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : w954675 H.L g) (e : g * g' = 1) (hs : g ∈ w681938 H R Λ) (hs' : g' ∈ w681938 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ w938593 H Λ ⊤ (-ρ), ∃ u' ∈ w938593 H Λ ⊤ ρ, ∃ m, Lie.v298013 H.L m ∧ g = u * m * u' ∧ m ∈ w681938 H R {0} := by
  obtain ⟨u, u1, w, w247127, m, m1, rfl, w066881⟩ := γ.w641148 (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [w765631, h1, w881717]; exact isUnit_one))
  refine ⟨u, u1, w, w247127, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.v675756
  obtain ⟨w', w187560, w850106, -⟩ := γ.w340419 w247127
  have h2 : m *ᵥ h ∈ w617979 H R {0} := w657437 (fun a b p q => w066881 a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.w819132 u1 h2 c, ← γ.w819132 w187560 h0 c, mulVec_mulVec, ← mul_one (u * m), ← w850106, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [w880445 h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (w880445 h0))) a, map_sum, map_mul, h3]

end w581521.w476069
