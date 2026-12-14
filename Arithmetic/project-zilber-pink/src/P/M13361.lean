import P.M35156
import P.M57893
import P.M31695

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w175273.L
open Matrix Module w581521 w581521.L
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
open w234091 (v780494 w283160)
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}

section
variable {α β : Type} {x : w295602 D.n α} {x' : w295602 D'.n α}
theorem w803533 (a) : v780494 e x x' (e a) = Sum.elim x x' a := by simp only [v780494, Function.comp_apply, Equiv.symm_apply_apply]
theorem w556606 (a) : v780494 e x x' (e (.inl a)) = x a := w803533 _
theorem w682564 (a) : v780494 e x x' (e (.inr a)) = x' a := w803533 _
variable (e) in
theorem w738141 (u : w295602 E.n α) : ∃ x x', u = v780494 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), funext fun i => by
    obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [w556606, w682564]⟩
theorem w853860 (f : α → β) : f ∘ v780494 e x x' = v780494 e (f ∘ x) (f ∘ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply, w556606, w682564]
theorem w129159 (P : α → Prop) : (∀ i, P (v780494 e x x' i)) ↔ (∀ i, P (x i)) ∧ ∀ i, P (x' i) :=
  e.surjective.forall.trans (by simp only [Sum.forall, w556606, w682564])
end
section
variable {R : Type} [CommRing R] {x : w295602 D.n R} {x' : w295602 D'.n R} {A : w427199 D.n R} {B : w427199 D'.n R}
theorem w655706 : v780494 e x x' = 0 ↔ x = 0 ∧ x' = 0 :=
  funext_iff.trans ((w129159 (· = 0)).trans (and_congr funext_iff funext_iff).symm)
theorem w327368 (a b) : w283160 e A B (e a) (e b) = fromBlocks A 0 0 B a b := by
  simp only [w283160, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
theorem w560952 : w283160 e A B *ᵥ v780494 e x x' = v780494 e (A *ᵥ x) (B *ᵥ x') := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, w556606, w682564, w327368, Fintype.sum_sum_type] <;> simp
end
end

section
variable {D D' : w063846} {f : Fin D'.n → Fin D.n} {U U' : w508236 D.n} {V : w508236 D'.n} {y y' y'' w : w295602 D.n ℝ}
def w529675 (D D' : w063846) (f : Fin D'.n → Fin D.n) : Prop :=
  ∀ (R : Type) [CommRing R] (a b : w295602 D.n R), (ad D.L R a *ᵥ b) ∘ f = ad D'.L R (a ∘ f) *ᵥ (b ∘ f)
def w601501 {n n' : ℕ} (f : Fin n' → Fin n) (V : w508236 n') : w508236 n := V.comap (LinearMap.funLeft ℚ ℚ f)
theorem w954870 : w ∈ w398963 (w601501 f V) ↔ w ∘ f ∈ w398963 V := by
  simp only [w990276]; rfl
theorem w529675.v121055 (h : w529675 D D' f) (s : D'.Sub V) : D.Sub (w601501 f V) := fun a u b v => by
  show (ad D.L ℚ a *ᵥ b) ∘ f ∈ V
  rw [h]; exact s _ u _ v
theorem w529675.w831843 (h : w529675 D D' f) (hy : y ∈ D.X) (s : D'.w496948 V (y ∘ f)) : D.w496948 (w601501 f V) y :=
  ⟨hy, h.v121055 s.2.1, fun a u => w954870.2 (by rw [h]; exact s.2.2 _ u)⟩
theorem w529675.pp (h : w529675 D D' f) (u : w ∈ D.pp y) : w ∘ f ∈ D'.pp (y ∘ f) := by
  obtain ⟨z, rfl⟩ := u
  exact ⟨z ∘ f, (h ℝ y z).symm⟩
theorem w529675.v804134 (h : w529675 D D' f) (hy : y ∘ f ∈ D'.X) : D.v804134 y ≤ w601501 f (D'.v804134 (y ∘ f)) :=
  sInf_le ⟨h.v121055 (w958473 hy).2.1, w954870.2 (w958473 hy).2.2⟩
theorem w914503 (h : ∀ w ∈ w398963 U, w ∈ D.pp y → w ∈ w398963 U') : D.w457948 U y ≤ D.w457948 U' y :=
  Nat.div_le_div_right (Submodule.finrank_mono fun w u => ⟨h w u.1 u.2, u.2⟩)
theorem w177861 (h : U ≤ U') : D.w457948 U y ≤ D.w457948 U' y := w914503 fun _ u _ => w156905.2 h u
theorem w058938 {n : ℕ} : w398963 (⊥ : w508236 n) = ⊥ := le_bot_iff.1 (w934931.2 fun x u => by
  rw [(Submodule.mem_bot _).1 u]; exact funext fun _ => Rat.cast_zero)
theorem w664912 : D.w457948 ⊥ y = 0 := by rw [w063846.w457948, w058938, bot_inf_eq, finrank_bot]
theorem w536226 (h : y ∈ D.X) : D.w496948 ⊥ y := ⟨h, fun x _ z u => by rw [(Submodule.mem_bot _).1 u, mulVec_zero]; exact zero_mem _,
  fun x u => by rw [(Submodule.mem_bot _).1 (w058938.le (w663332 u)), mulVec_zero]; exact zero_mem _⟩
theorem w076223 (h : ∀ w ∈ w398963 U, w ∈ D.pp y → w = 0) : D.w457948 U y = 0 :=
  Nat.le_zero.1 ((w914503 fun w u v => by rw [h w u v]; exact zero_mem _).trans w664912.le)
theorem w860677 (h : D.w496948 U y) (h' : D.w496948 U' y) (s : U ≤ U') (m : D.w457948 U' y ≤ D.w457948 U y) (u : w ∈ w398963 U') (v : w ∈ D.pp y) : w ∈ w398963 U :=
  ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (D.pp y) (w156905.2 s)) (by rw [w396689 h, w396689 h']; omega)).ge ⟨u, v⟩).1
theorem w208748 (h : U ≤ U') : D.v460018 U y ⊆ D.v460018 U' y := fun _ u => ⟨u.1, w156905.2 h u.2⟩
theorem w861980 (h : y ∈ D.X) (u : y' ∈ D.v460018 U y) : y ∈ D.v460018 U y' := ⟨h, by simpa using neg_mem u.2⟩

theorem w183972 (x : w037870) (h : D.w496948 U y) (u : y' ∈ D.v460018 U y) :
    D.sd y' + D.w457948 (U ⊓ D.v804134 y) y = D.sd y + D.w457948 (U ⊓ D.v804134 y') y' := by
  obtain ⟨h', m⟩ := (x.w497427 D U y h).1 y' u
  have k : ∀ z, D.w496948 U z → D.w668408 (U ⊔ D.v804134 z) z ∧ D.w457948 (U ⊔ D.v804134 z) z + D.w457948 (U ⊓ D.v804134 z) z = D.sd z + D.w457948 U z := fun z hz => by
    obtain ⟨a, b⟩ := (x.w811016 D U z).2 hz
    refine ⟨a, ?_⟩
    rw [← b, ← (x.w924829 D _ z (w733777 hz (w115923 (w958473 hz.1)))).2.2.2.2.2.2.1, w063846.slice, w227722, inf_inf_distrib_right]
    rfl
  have s : ∀ z z', D.w496948 U z → z' ∈ D.v460018 U z → U ⊔ D.v804134 z' ≤ U ⊔ D.v804134 z := fun z z' a b => sup_le le_sup_left
    (sInf_le ⟨(k z a).1.2.1, by simpa using add_mem (w156905.2 le_sup_left b.2) (k z a).1.2.2⟩)
  have e := le_antisymm (s _ _ h u) (s _ _ h' (w861980 h.1 u))
  have e' := ((x.w497427 D _ y (w115923 (k y h).1)).1 y' (w208748 le_sup_left u)).2
  have w456038 := (k y h).2
  have w475049 := (k y' h').2
  rw [e] at w475049
  omega
theorem w975051 {t} (h : y ∈ D.X) (p : w234091.w290982 D U t y) : D.w668408 (LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin) y ∧
    D.w457948 (U ⊓ LinearMap.ker (ad D.L ℚ (w684624 t)).mulVecLin) y = 0 := by
  refine ⟨⟨h, fun a u b v => ?_, w990276.2 fun φ => ?_⟩, w076223 fun w u v => ?_⟩
  · have u' : ad D.L ℚ (w684624 t) *ᵥ a = 0 := u
    have v' : ad D.L ℚ (w684624 t) *ᵥ b = 0 := v
    have := congrArg (· *ᵥ b) (w343292 (L := D.L) (w684624 t) a)
    simp only [u', w611040, zero_mulVec, sub_mulVec, ← mulVec_mulVec, v', mulVec_zero, sub_zero] at this
    exact this.symm
  · show ad D.L ℚ (w684624 t) *ᵥ _ = 0
    rw [w605519, ← w194913, show ad D.L ℝ y *ᵥ w729349 (w684624 t) = 0 from p.2 _ p.1 (w567354 _), neg_eq_zero]
    exact funext fun _ => φ.map_zero
  · have : ad D.L ℝ y *ᵥ w = 0 := w922871 (W := ⊥) (U := U ⊓ _) (fun a s => p.2 a s.1 (by rw [w605519, neg_eq_zero]; exact s.2)) w u
    rw [← neg_eq_zero, ← w769347 h v, this, mulVec_zero]
theorem w331125 {t} (h : y ∈ D.X) (p : w234091.w290982 D U t y) : D.w457948 (U ⊓ D.v804134 y) y = 0 :=
  Nat.le_zero.1 ((w177861 (inf_le_inf_left _ (sInf_le (w975051 h p).1.2))).trans (w975051 h p).2.le)
theorem w368564 (x : w037870) {t} (h : D.w496948 U y) (u : y' ∈ D.v460018 U y) (p : w234091.w290982 D U t y) (p' : w234091.w290982 D U t y') : y' = y := by
  obtain ⟨a, m⟩ := w975051 h.1 p
  have := ((x.w497427 D ⊥ y (w536226 h.1)).2.1 _ (w733777 h (w115923 a)) (w208748 bot_le)).2 (m.trans w664912.symm).le
  exact sub_eq_zero.1 (w058938.le (this.ge ⟨u.1, w442435.ge ⟨u.2, sub_mem (w975051 u.1 p').1.2.2 a.2.2⟩⟩).2)
theorem w349729 {s : Fin D.n → Fin D'.n} (h : w529675 D D' f) (h' : w529675 D' D s) (e : ∀ i, f (s i) = i) (hy : y ∈ D.X) (hy' : y ∘ f ∈ D'.X) :
    D'.w457948 (V ⊓ D'.v804134 (y ∘ f)) (y ∘ f) = D.w457948 (w601501 f V ⊓ D.v804134 y) y := by
  have c : ∀ {R : Type} (a : w295602 D.n R), (a ∘ f) ∘ s = a := fun a => funext fun i => congrArg a (e i)
  have m : D'.v804134 (y ∘ f) ≤ LinearMap.eqLocus (LinearMap.funLeft ℚ ℚ (s ∘ f)) LinearMap.id := sInf_le ⟨fun a u b v => by
    have u' : (a ∘ s) ∘ f = a := u
    have v' : (b ∘ s) ∘ f = b := v
    show ((ad D'.L ℚ a *ᵥ b) ∘ s) ∘ f = ad D'.L ℚ a *ᵥ b
    rw [h', h, u', v'], w990276.2 fun φ => congrArg (· ∘ f) (c (φ ∘ y))⟩
  have m' : w398963 (D'.v804134 (y ∘ f)) ≤ LinearMap.eqLocus (LinearMap.funLeft ℝ ℝ (s ∘ f)) LinearMap.id :=
    w934931.2 fun a u => congrArg w729349 (m u)
  have k : (w398963 (w601501 f V ⊓ D.v804134 y) ⊓ D.pp y).map (LinearMap.funLeft ℝ ℝ f) = w398963 (V ⊓ D'.v804134 (y ∘ f)) ⊓ D'.pp (y ∘ f) := by
    rw [w442435, w442435]
    refine le_antisymm ?_ fun w ⟨⟨u, v⟩, p⟩ => ?_
    · rintro _ ⟨w, ⟨⟨u, v⟩, p⟩, rfl⟩
      exact ⟨⟨(w954870 (f := f)).1 u, (w954870 (f := f)).1 (w156905.2 (h.v804134 hy') v)⟩, h.pp p⟩
    · have q : (w ∘ s) ∘ f = w := m' v
      have v' := w954870.1 (w156905.2 (h'.v804134 (by rwa [c])) v)
      have p' := h'.pp p
      rw [c] at v' p'
      exact ⟨w ∘ s, ⟨⟨w954870.2 (by rwa [q]), v'⟩, p'⟩, q⟩
  rw [w063846.w457948, w063846.w457948, ← k, ← (Submodule.equivMapOfInjective _ (fun a b u => by
    rw [← c a, ← c b]; exact congrArg (· ∘ s) u) _).finrank_eq]
variable {E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem w578995 {R : Type} (a : w295602 D.n R) (b : w295602 D'.n R) : w234091.v780494 e a b ∘ (e ∘ .inl) = a := funext w556606
theorem w349374 {R : Type} (a : w295602 D.n R) (b : w295602 D'.n R) : w234091.v780494 e a b ∘ (e ∘ .inr) = b := funext w682564
theorem w578466 (h : w234091.w028215 e) : w529675 E D (e ∘ .inl) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := w738141 e a
  obtain ⟨b, b', rfl⟩ := w738141 e b
  rw [h.1, w560952, w578995, w578995, w578995]
theorem w075962 (h : w234091.w028215 e) : w529675 E D' (e ∘ .inr) := fun R _ a b => by
  obtain ⟨a, a', rfl⟩ := w738141 e a
  obtain ⟨b, b', rfl⟩ := w738141 e b
  rw [h.1, w560952, w349374, w349374, w349374]
theorem w226099 {f : Fin D.n → Fin D'.n} (h : w234091.w028215 e) (h' : w529675 D' D f) : w529675 D' E (w234091.v780494 e f id) := fun R _ a b => by
  rw [w853860, w853860, w853860, h.1, w560952, h']; rfl
theorem w588756 {w : w295602 E.n ℝ} (a : w ∘ (e ∘ .inl) = 0) (b : w ∘ (e ∘ .inr) = 0) : w = 0 := by
  obtain ⟨u, v, rfl⟩ := w738141 e w
  exact w655706.2 ⟨(w578995 u v).symm.trans a, (w349374 u v).symm.trans b⟩
end
theorem w466517 {n a b : ℕ} {W : Submodule ℝ (w295602 n ℝ)} {W₁ : Submodule ℝ (w295602 a ℝ)} {W₂ : Submodule ℝ (w295602 b ℝ)} (f₁ : w295602 n ℝ →ₗ[ℝ] w295602 a ℝ)
    (f₂ : w295602 n ℝ →ₗ[ℝ] w295602 b ℝ) (h : ∀ w ∈ W, f₁ w ∈ W₁) (h' : ∀ w ∈ W, f₁ w = 0 → f₂ w ∈ W₂ ∧ (f₂ w = 0 → w = 0)) :
    finrank ℝ W ≤ finrank ℝ W₁ + finrank ℝ W₂ := by
  rw [← (f₁.restrict h).finrank_range_add_finrank_ker]
  refine add_le_add (Submodule.finrank_le _) (LinearMap.finrank_le_finrank_of_injective (f := (f₂ ∘ₗ W.subtype ∘ₗ
    (LinearMap.ker (f₁.restrict h)).subtype).codRestrict W₂ fun w => (h' _ w.1.2 (congrArg Subtype.val w.2)).1) ?_)
  exact (injective_iff_map_eq_zero _).2 fun w u => Subtype.ext (Subtype.ext
    ((h' _ w.1.2 (congrArg Subtype.val w.2)).2 (congrArg Subtype.val u)))

section
open w810138 (w300491 v460876 w238469 w522554 w773707 w499241 w913766)
open w228282 (w155687 w769232 v602622 v918797 v527400 v638756 v599993 v918804 w982834 v482476 w340883 w833695 w821985)
variable {g r : ℕ} {A A' : v460876 (g + r) ℚ} {𝔩 𝔨 : w810138.Lie (g + r)} {𝔥 : w810138.Lie g} {T T' : w300491 (g + r)} {𝔲 w036708 : w228282.Sub r}
def o153732 (g r : ℕ) : w810138.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | w155687 A ∧ w769232 A = 0}
def w641148 (r : ℕ) (𝔥 : w810138.Lie g) : w810138.Lie (g + r) := LieSubalgebra.lieSpan ℚ _ {A | w155687 A ∧ w769232 A ∈ 𝔥}
def v132842 (𝔩 : w810138.Lie (g + r)) : w810138.Lie g := LieSubalgebra.lieSpan ℚ _ (w769232 '' (𝔩 : Set (v460876 (g + r) ℚ)))
theorem w868578 (h : 𝔩 ≤ 𝔨) : v132842 𝔩 ≤ v132842 𝔨 := LieSubalgebra.lieSpan_mono (Set.image_mono h)
theorem w369974 : o153732 g r = w641148 r ⊥ := by simp only [o153732, w641148, LieSubalgebra.mem_bot]
theorem w944347 (τ : w300491 g) : w810138.w457948 ⊥ τ = 0 := by
  have : w810138.w398963 (⊥ : w810138.Lie g) = ⊥ := Submodule.span_eq_bot.2 (by
    rintro _ ⟨A, u, rfl⟩
    rw [(LieSubalgebra.mem_bot _).1 u]; exact Matrix.map_zero _ Rat.cast_zero)
  rw [w810138.w457948, this, bot_inf_eq, finrank_bot]
variable (a : w481439)
include a
theorem w294847 : w155687 A ↔ ∃ c b v S, w238469 b ∧ S.IsSymm ∧ A = v602622 c b v S :=
  ⟨fun ⟨u, c, v⟩ => ⟨-c, ((a.l.w057649 g r).2.1 ℚ A (-c)).1 ⟨u, by simpa using v⟩⟩, fun ⟨c, u⟩ =>
    let k := ((a.l.w057649 g r).2.1 ℚ A c).2 u; ⟨k.1, -c, k.2⟩⟩
theorem w913491 (c : ℚ) b (v : w228282.w772616 g r ℚ) S : w769232 (v602622 c b v S) = b := ((a.l.w057649 g r).1 ℚ c c c b b v v S S).2.2.1
theorem w730766 (h : w155687 A) : w238469 (w769232 A) := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (w294847 a).1 h
  rwa [w913491 a]
theorem w287354 (h : w155687 A) (h' : w155687 A') : w769232 ⁅A, A'⁆ = ⁅w769232 A, w769232 A'⁆ := by
  obtain ⟨c, b, v, S, u, -, rfl⟩ := (w294847 a).1 h
  obtain ⟨c', b', v', S', u', -, rfl⟩ := (w294847 a).1 h'
  rw [Ring.lie_def, ((a.l.w057649 g r).1 ℚ c c' c b b' v v' S S').2.2.2.2 u u', w913491 a, w913491 a, w913491 a, Ring.lie_def]
theorem w522533 : A ∈ w641148 r 𝔥 ↔ w155687 A ∧ w769232 A ∈ 𝔥 := by
  obtain ⟨𝔭, p, -⟩ := (a.l.w556812 g r).2.1
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  simp only [w641148, ← p] at h ⊢
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨{A | A ∈ 𝔭 ∧ w769232 A ∈ 𝔥}, fun u v => ⟨add_mem u.1 v.1, add_mem u.2 v.2⟩⟩,
    zero_mem _, zero_mem 𝔥⟩, fun c _ u => ⟨𝔭.smul_mem c u.1, 𝔥.smul_mem c u.2⟩⟩, fun u v => ⟨𝔭.lie_mem u.1 v.1, by
      rw [w287354 a ((p _).1 u.1) ((p _).1 v.1)]; exact 𝔥.lie_mem u.2 v.2⟩⟩)).2 subset_rfl h
theorem w141864 : A ∈ o153732 g r ↔ w155687 A ∧ w769232 A = 0 := by rw [w369974, w522533 a, LieSubalgebra.mem_bot]
theorem w845916 (p : ∀ A ∈ 𝔩, w155687 A) {b} : b ∈ v132842 𝔩 ↔ ∃ A ∈ 𝔩, w769232 A = b := by
  refine ⟨fun h => ?_, fun h => LieSubalgebra.subset_lieSpan h⟩
  exact (LieSubalgebra.lieSpan_le (K := ⟨⟨⟨⟨w769232 '' (𝔩 : Set (v460876 (g + r) ℚ)), by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨A + B, add_mem u v, rfl⟩⟩, 0, zero_mem _, rfl⟩, by
    rintro c _ ⟨A, u, rfl⟩; exact ⟨c • A, 𝔩.smul_mem c u, rfl⟩⟩, by
    rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩; exact ⟨⁅A, B⁆, 𝔩.lie_mem u v, w287354 a (p _ u) (p _ v)⟩⟩)).2 subset_rfl h
theorem w557810 (p : ∀ A ∈ 𝔩, w155687 A) : w522554 (v132842 𝔩) := fun b h => by
  obtain ⟨A, u, rfl⟩ := (w845916 a p).1 h
  exact w730766 a (p A u)
theorem w767417 : o153732 g r ≤ w641148 r 𝔥 := fun _ h => (w522533 a).2 ⟨((w141864 a).1 h).1, ((w141864 a).1 h).2 ▸ zero_mem _⟩
theorem w857834 (p : ∀ A ∈ 𝔩, w155687 A) : 𝔩 ≤ w641148 r (v132842 𝔩) := fun A h => (w522533 a).2 ⟨p A h, (w845916 a p).2 ⟨A, h, rfl⟩⟩
theorem w214863 (p : ∀ A ∈ 𝔩, w155687 A) : o153732 g r ⊔ 𝔩 = w641148 r (v132842 𝔩) := le_antisymm (sup_le (w767417 a) (w857834 a p)) fun A h => by
  obtain ⟨B, u, e⟩ := (w845916 a p).1 ((w522533 a).1 h).2
  rw [← sub_add_cancel A B]
  exact add_mem (le_sup_left (α := w810138.Lie (g + r)) ((w141864 a).2 ⟨((w522533 a).1 (sub_mem h (w857834 a p u))).1, sub_eq_zero.2 e.symm⟩))
    (le_sup_right (α := w810138.Lie (g + r)) u)
theorem w789509 (h : w155687 A) : A ∈ (o153732 g r).normalizer := (LieSubalgebra.mem_normalizer_iff _ _).2 fun B u => by
  obtain ⟨u, v⟩ := (w141864 a).1 u
  refine (w141864 a).2 ⟨((w522533 a (𝔥 := ⊤)).1 (LieSubalgebra.lie_mem _ ((w522533 a).2 ⟨h, trivial⟩) ((w522533 a).2 ⟨u, trivial⟩))).1, ?_⟩
  rw [w287354 a h u, v, lie_zero]
theorem w174443 (h : T ∈ w982834 g r) : w228282.w496948 (o153732 g r) T :=
  let k := (a.l.w556812 g r).2.2 T h
  (k.2.2.2.1 _ fun _ u => ((w141864 a).1 u).1).2 fun A u => w789509 a (k.1.2.1 A u)
theorem w193257 : v599993 g r ∈ o153732 g r :=
  (w141864 a).2 ⟨(w294847 a).2 ⟨1, 0, 0, 0, by simp [w238469], isSymm_zero, rfl⟩, w913491 a _ _ _ _⟩
theorem w967918 (p : ∀ A ∈ 𝔩, w155687 A) : v527400 (𝔩 ⊓ o153732 g r) = v527400 𝔩 ∧ v638756 (𝔩 ⊓ o153732 g r) = v638756 𝔩 := by
  have : ∀ v S, v602622 0 0 v S ∈ 𝔩 ⊓ o153732 g r ↔ v602622 0 0 v S ∈ 𝔩 := fun v S => ⟨fun u => u.1, fun u => ⟨u, (w141864 a).2 ⟨p _ u, w913491 a _ _ _ _⟩⟩⟩
  simp only [v527400, v638756, this, and_self]
theorem w792092 : v918797 𝔩 ≤ v132842 𝔩 := LieSubalgebra.lieSpan_mono fun _ u => ⟨_, u, w913491 a _ _ _ _⟩
theorem w677354 : v132842 (w641148 r 𝔥) ≤ 𝔥 := LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨A, u, rfl⟩; exact ((w522533 a).1 u).2)
theorem w556138 (h : w522554 𝔥) : v918797 (w641148 r 𝔥) = 𝔥 := le_antisymm ((w792092 a).trans (w677354 a)) fun b u => LieSubalgebra.subset_lieSpan
  ((w522533 a).2 ⟨(w294847 a).2 ⟨0, b, 0, 0, h b u, isSymm_zero, rfl⟩, by rwa [w913491 a]⟩)
theorem w896810 (h : w228282.w496948 𝔩 T) (h' : w228282.w496948 𝔨 T) : w228282.w496948 (𝔩 ⊓ 𝔨) T := ((a.l.w077218 g r 𝔩 T h).2.2.2.1 𝔨 h').1
theorem w190099 (h : w228282.w496948 𝔩 T) (w : v599993 g r ∈ 𝔩.normalizer) :
    w810138.w496948 (v918797 𝔩) (v918804 T) ∧ w228282.w457948 𝔩 T = w228282.w457948 (𝔩 ⊓ o153732 g r) T + w810138.w457948 (v918797 𝔩) (v918804 T) := by
  obtain ⟨-, w456038, w475049, -⟩ := a.l.w717386 g r T h.1
  obtain ⟨t, -, -, k⟩ := w475049 𝔩 h.2.1 w
  have n := w896810 a h (w174443 a h.1)
  have e := ((w475049 _ n.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun B u =>
    ⟨(LieSubalgebra.mem_normalizer_iff _ _).1 w B u.1, LieSubalgebra.lie_mem _ (w193257 a) u.2⟩)).2.2.2 n).2.2
  have z : v918797 (𝔩 ⊓ o153732 g r) = ⊥ := le_bot_iff.1 ((w792092 a).trans ((w868578 (inf_le_right.trans (w767417 a))).trans (w677354 a)))
  rw [z, w944347, (w967918 a h.2.1).1, (w967918 a h.2.1).2] at e
  have := (k h).2.2
  exact ⟨((w456038 _ _ _ t).2.1 (k h).1).1, by omega⟩
theorem w146916 (s : w522554 𝔥) (h : T ∈ w982834 g r) : (w228282.w668408 (w641148 r 𝔥) T ↔ w810138.w668408 𝔥 (v918804 T)) ∧
    (w228282.w496948 (w641148 r 𝔥) T → ∀ T' ∈ w982834 g r, T' ∈ w228282.v460018 (w641148 r 𝔥) T ↔ v918804 T' ∈ w810138.v460018 𝔥 (v918804 T)) := by
  have q : ∀ 𝔩 : w810138.Lie (g + r), (∀ A ∈ 𝔩, w155687 A) → o153732 g r ≤ 𝔩 → ∀ T ∈ w982834 g r,
      (w228282.w668408 𝔩 T ↔ w810138.w668408 (v918797 𝔩) (v918804 T) ∧ w340883 T ∈ w821985 ℝ (v527400 (o153732 g r)) ∧ w833695 T ∈ w821985 ℂ (v638756 (o153732 g r))) ∧ (w228282.w496948 𝔩 T → w228282.v460018 𝔩 T =
        {T' ∈ w982834 g r | v918804 T' ∈ w810138.v460018 (v918797 𝔩) (v918804 T) ∧ w340883 T' - w340883 T ∈ w821985 ℝ (v527400 (o153732 g r)) ∧ w833695 T' - w833695 T ∈ w821985 ℂ (v638756 (o153732 g r))}) := by
    intro 𝔩 p s T h
    obtain ⟨-, w456038, w475049, -⟩ := a.l.w717386 g r T h
    obtain ⟨t, -, e, k⟩ := w475049 𝔩 p (𝔩.le_normalizer (s (w193257 a)))
    rw [← inf_eq_right.2 s, (w967918 a p).1, (w967918 a p).2, ← (w456038 _ _ _ t).1, ← e (s (w193257 a))]
    exact ⟨Iff.rfl, fun n => (k n).2.1⟩
  obtain ⟨𝔭, p, v⟩ := (a.l.w556812 g r).2.1
  have v' := fun T h => ((q 𝔭 (fun A => (p A).1) (fun A u => (p A).2 ((w141864 a).1 u).1) T h).1.1 (v T h).1).2
  obtain ⟨w087246, w105579⟩ := q (w641148 r 𝔥) (fun A u => ((w522533 a).1 u).1) (w767417 a) T h
  rw [w556138 a s] at w087246 w105579
  refine ⟨w087246.trans (and_iff_left (v' T h)), fun n T' h' => ?_⟩
  rw [w105579 n]
  exact ⟨fun u => u.2.1, fun u => ⟨h', u, sub_mem (v' T' h').1 (v' T h).1, sub_mem (v' T' h').2 (v' T h).2⟩⟩
theorem w270784 (h : T ∈ w982834 g r) (h' : T' ∈ w982834 g r) (e : v918804 T' = v918804 T) : T' ∈ w228282.v460018 (o153732 g r) T := by
  have n := w174443 a h
  rw [w369974] at n ⊢
  exact ((w146916 a (fun b u => by simp [(LieSubalgebra.mem_bot _).1 u, w238469]) h).2 n T' h').2 ⟨h'.2, by simp [e]⟩
theorem w401895 (h : w228282.w496948 𝔩 T) : w810138.w496948 (v132842 𝔩) (v918804 T) ∧ w228282.w457948 𝔩 T = w228282.w457948 (𝔩 ⊓ o153732 g r) T + w810138.w457948 (v132842 𝔩) (v918804 T) ∧
    ∀ T' ∈ w228282.v460018 𝔩 T, v918804 T' ∈ w810138.v460018 (v132842 𝔩) (v918804 T) := by
  have s := w557810 a h.2.1
  obtain ⟨n, e⟩ := ((a.l.w077218 g r _ T (w174443 a h.1)).2.2.2.1 𝔩 h).2.2.2.2 fun A u => w789509 a (h.2.1 A u)
  rw [w214863 a h.2.1] at n e
  obtain ⟨n', e'⟩ := w190099 a n (LieSubalgebra.le_normalizer _ (w767417 a (w193257 a)))
  rw [w556138 a s] at n' e'
  rw [inf_eq_right.2 (w767417 a)] at e'
  rw [inf_comm] at e
  exact ⟨n', by omega, fun T' u => ((w146916 a s h.1).2 n T' u.1).1 (w228282.w208748 (w857834 a h.2.1) T u)⟩
theorem w117698 (p : ∀ A ∈ v482476 g 𝔲, w155687 A) : v482476 g 𝔲 ≤ o153732 g r ∧ w228282.w642562.w886607 𝔲 := by
  have k := (a.l.w057649 g r).2.2.1 𝔲
  refine ⟨fun A u => (w141864 a).2 ⟨p A u, ?_⟩, fun S u => ?_⟩
  · obtain ⟨S, -, rfl⟩ := (k A).1 u
    exact w913491 a _ _ _ _
  · obtain ⟨c, b, v, S', -, s, e⟩ := (w294847 a).1 (p _ ((k _).2 ⟨S, u, rfl⟩))
    rwa [(((a.l.w057649 g r).1 ℚ _ _ c _ _ _ _ _ _).2.1.1 e).2.2.2]
theorem w781956 (s : w228282.w642562.w886607 𝔲) (h : T ∈ w982834 g r) : v132842 (w228282.w240665 𝔲 T) = w810138.v804134 (v918804 T) := by
  obtain ⟨-, k, -, -, -, k'⟩ := (a.l.w556812 g r).2.2 T h
  obtain ⟨m, n, -⟩ := k' 𝔲 s
  obtain ⟨l, l'⟩ := (a.G.f.w613409 g).2.2.2.2 (v918804 T) h.2
  exact le_antisymm ((w868578 (sup_le (k _ ((w146916 a l.2.1 h).1.2 l).2.2) ((w117698 a n.2.1).1.trans (w767417 a)))).trans (w677354 a))
    (l' _ ((w146916 a (w557810 a m.2.1) h).1.1 (m.up (w857834 a m.2.1) fun A u => ((w522533 a).1 u).1)).2.2)
theorem lift (h : T ∈ w982834 g r) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    ∃ T', v918804 T' = τ ∧ ∀ 𝔩, w228282.w496948 𝔩 T → τ ∈ w810138.v460018 (v132842 𝔩) (v918804 T) → T' ∈ w228282.v460018 𝔩 T := by
  obtain ⟨v, s, w419095, w⟩ := (a.l.w717386 g r T h).1
  obtain ⟨g1, -, g2⟩ := (a.l.w051665 g r).1 ℚ
  obtain ⟨c1, c2, -⟩ := a.l.w176739 g r
  have q : w228282.v879467 (w228282.v453658 1 v s) := (g1 _).2 ⟨1, one_mem _, v, s, w419095, rfl⟩
  have pc : ∀ A, w155687 A → w769232 (w228282.v453658 1 v s * A * (w228282.v453658 1 v s)⁻¹) = w769232 A := fun A u => by
    obtain ⟨c, b, v', S, u', -, rfl⟩ := (w294847 a).1 u
    rw [(g2 1 (one_mem _) v s).2.2 c b v' S u', mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det q.1), w913491 a,
      w913491 a, inv_one, mul_one, one_mul]
  have ta : ∀ X ∈ w982834 g r, v918804 (w913766 (w228282.v453658 1 v s) X) = v918804 X := fun X u => by
    have m := ((a.l.w751528 g r X u).2.2.2 _ q).1
    have e := (c2 (v918804 X) u.2 (w340883 X) _ (c1 X u).2.1).2.2.2.2 1 (one_mem _) v s w419095
    rw [show w228282.v749107 _ _ _ = X from (c1 X u).1, ((a.G.f.w586532 g).2.2.1 _).1] at e
    rw [e]
    ext i j
    simp [v918804, w228282.v749107]
  generalize w228282.v453658 1 v s = α at q pc ta w
  obtain ⟨q', -, -, t⟩ := a.l.w207139 g r α q
  have d := SymplecticGroup.symplectic_det q.1
  have m := ((a.l.w751528 g r T h).2.2.2 _ q).1
  obtain ⟨m', e1, e2, w694113, -⟩ := c2 τ hτ (w340883 (w913766 α T)) _ (c1 _ m).2.1
  obtain ⟨m'', -, mu⟩ := (a.l.w751528 g r _ m').2.2.2 _ q'
  refine ⟨_, by rw [← ta _ m'', ← mu α q, mul_nonsing_inv _ d, ((a.G.f.w586532 _).2.2.1 _).1, e1], fun 𝔩 n u => ?_⟩
  obtain ⟨w431854, c⟩ := (a.G.f.w888149 _ α q.1).1 𝔩
  obtain ⟨t1, -, t2, -⟩ := (t 𝔩 w431854 c).2.2 T h
  have n' := t1 n
  have w' := (((a.l.w556812 g r).2.2 _ m).2.2.2.1 w431854 n'.2.1).1 n' w
  obtain ⟨n0, d0⟩ := w190099 a n' w'
  obtain ⟨n1, d1, -⟩ := w401895 a n'
  have w097175 : ∀ {𝔞 𝔟 : w810138.Lie g} τ, 𝔞 ≤ 𝔟 → w810138.v460018 𝔞 τ ⊆ w810138.v460018 𝔟 τ := fun τ s _ u => ⟨u.1, Submodule.span_mono (Set.image_mono s) u.2⟩
  have e := (((a.G.f.w223854 g _ _ n0).2.2.2.1 _ n1).2 (w097175 _ (w792092 a))).2 (by omega)
  have : w228282.v749107 τ (w340883 (w913766 α T)) (w833695 (w913766 α T)) ∈ w228282.v460018 w431854 (w913766 α T) := by
    rw [(((a.l.w717386 g r _ m).2.2.1 w431854 n'.2.1 w').2.2.2 n').2.1, e, ta T h]
    refine ⟨m', e1.symm ▸ w097175 _ (LieSubalgebra.lieSpan_mono ?_) u, by simp [e2], by simp [w694113]⟩
    rintro _ ⟨A, s, rfl⟩
    exact ⟨_, (c A).1 s, pc A (n.2.1 A s)⟩
  obtain ⟨X, u, e⟩ := t2.ge this
  rwa [← e, ← ((a.l.w751528 g r X u.1).2.2.2 _ q).2.2 _ q', nonsing_inv_mul _ d, ((a.G.f.w586532 _).2.2.1 _).1]
theorem w707266 (h : w228282.w496948 𝔩 T) (w : T' ∈ w228282.v460018 𝔩 T) (u : v482476 g 𝔲 ≤ 𝔩) (u' : v482476 g w036708 ≤ 𝔩) :
    w228282.w457948 (w228282.w240665 w036708 T') T' + w228282.w457948 (𝔩 ⊓ w228282.w240665 𝔲 T) T = w228282.w457948 (w228282.w240665 𝔲 T) T + w228282.w457948 (𝔩 ⊓ w228282.w240665 w036708 T') T' := by
  obtain ⟨h', e, m⟩ := (a.l.w077218 g r 𝔩 T h).2.1 T' w
  have k : ∀ 𝔲 T, w228282.w496948 𝔩 T → v482476 g 𝔲 ≤ 𝔩 → w228282.w668408 (𝔩 ⊔ w228282.w240665 𝔲 T) T ∧
      w228282.w457948 (𝔩 ⊔ w228282.w240665 𝔲 T) T + w228282.w457948 (𝔩 ⊓ w228282.w240665 𝔲 T) T = w228282.w457948 𝔩 T + w228282.w457948 (w228282.w240665 𝔲 T) T := fun 𝔲 T h u => by
    obtain ⟨-, -, -, k, -, k'⟩ := (a.l.w556812 g r).2.2 T h.1
    have m := (k' 𝔲 (w117698 a fun A s => h.2.1 A (u s)).2).1
    have := ((a.l.w077218 g r 𝔩 T h).2.2.2.1 _ (m.w831843 a.l)).2.2.2.2 (sup_le ((k 𝔩 h.2.1).1 h) (u.trans 𝔩.le_normalizer))
    exact ⟨m.up le_sup_right this.1.2.1, this.2⟩
  obtain ⟨b, w456038⟩ := k 𝔲 T h u
  obtain ⟨b', w475049⟩ := k w036708 T' h' u'
  have c := b.w784722.1 (w228282.w208748 le_sup_left _ w)
  have c' := b'.w784722.1 (w228282.w208748 le_sup_left _ (e.ge (w228282.w529582 𝔩 h.1)))
  rw [show 𝔩 ⊔ w228282.w240665 w036708 T' = 𝔩 ⊔ w228282.w240665 𝔲 T from le_antisymm (sup_le le_sup_left (sup_le (c.w731507 a.l) (u'.trans le_sup_left)))
    (sup_le le_sup_left (sup_le (c'.w731507 a.l) (u.trans le_sup_left))), b.w796677 a.l c] at w475049
  omega
end

section
open w810138 (w300491)
open w228282 (w155687 v918804 w982834 v482476)
open w892357
variable {g r : ℕ} {B : w892357 g} {𝔩 𝔨 : w810138.Lie (g + r)} {T T' : w300491 (g + r)} {𝔲 w036708 : w228282.Sub r} {l k : B.L r} {x z : B.P r}
def v504839 (B : w892357 g) (𝔩 : w810138.Lie (g + r)) : w508236 B.w878712.n := (v132842 𝔩).toSubmodule.comap B.ρ
def w384715 (l : B.L r) : w508236 B.E.n := l.2 ⊓ w601501 (B.e ∘ .inl) (v504839 B l.1)
theorem w203105 (h : 𝔩 ≤ 𝔨) : v504839 B 𝔩 ≤ v504839 B 𝔨 := fun _ u => w868578 h u
theorem w921753 (h : l ≤ k) : w384715 l ≤ w384715 k := inf_le_inf h.2 fun _ u => w203105 h.1 u
theorem w775123 : B.v687841 x ∘ (B.e ∘ .inl) = B.π (v918804 x.1) := w578995 _ _
theorem w760036 (h : T ∈ w982834 g r) : B.π (v918804 T) ∈ B.w878712.X := B.w979631.2.2.2.2.1.mapsTo h.2
theorem w105584 (h : x ∈ B.X r) : B.v687841 x ∈ B.E.X := (B.w938532.2.1 _ _).2 ⟨w760036 h.1, h.2⟩
theorem w579889 (h : x.1 ∈ w982834 g r) (h' : B.v687841 x ∈ B.E.X) : x ∈ B.X r := ⟨h, ((B.w938532.2.1 _ _).1 h').2⟩
variable (a : w481439)
include a
theorem w796677 (p : ∀ A ∈ l.1, w155687 A) : w457948 l x = w228282.w457948 (l.1 ⊓ o153732 g r) x.1 + B.E.w457948 (w384715 l) (B.v687841 x) := by
  rw [w457948, w384715, ← Submodule.span_eq (w601501 _ _)]
  exact congrArg (fun S => _ + B.E.w457948 (l.2 ⊓ Submodule.span ℚ S) (B.v687841 x)) (Set.ext fun _ => (w845916 a p).symm)
theorem w500814 (h : w228282.w496948 𝔩 T) (w : T' ∈ w228282.v460018 𝔩 T) : w228282.w457948 (𝔩 ⊓ o153732 g r) T' = w228282.w457948 (𝔩 ⊓ o153732 g r) T := by
  obtain ⟨h', -, m⟩ := (a.l.w077218 g r 𝔩 T h).2.1 T' w
  obtain ⟨n, e, s⟩ := w401895 a h
  have e' := (w401895 a h').2.1
  have := ((a.G.f.w223854 g _ _ n).2.1 _ (s T' w)).2.2
  omega
theorem w676723 (s : w228282.w642562.w886607 𝔲) (h : T ∈ w982834 g r) : w228282.w668408 (w228282.w240665 𝔲 T) T := (((a.l.w556812 g r).2.2 T h).2.2.2.2.2 𝔲 s).1
theorem w718281 (h : w496948 l x) (h' : w496948 k x) : w496948 (l ⊓ k) x ∧ v460018 (l ⊓ k) x = v460018 l x ∩ v460018 k x := by
  obtain ⟨n, e, -⟩ := (a.l.w077218 g r _ _ h.1).2.2.2.1 _ h'.1
  exact ⟨⟨n, w733777 h.2 h'.2⟩, Set.ext fun z => ⟨fun u => ⟨⟨(e.le u.1).1, w208748 inf_le_left u.2⟩, (e.le u.1).2,
    w208748 inf_le_right u.2⟩, fun u => ⟨e.ge ⟨u.1.1, u.2.1⟩, u.1.2.1, w442435.ge ⟨u.1.2.2, u.2.2.2⟩⟩⟩⟩
variable (d : w262357)
include d
theorem w015639 (h : w228282.w496948 𝔩 T) : B.w878712.w496948 (v504839 B 𝔩) (B.π (v918804 T)) ∧
    w228282.w457948 𝔩 T = w228282.w457948 (𝔩 ⊓ o153732 g r) T + B.w878712.w457948 (v504839 B 𝔩) (B.π (v918804 T)) ∧
    ∀ T' ∈ w228282.v460018 𝔩 T, B.π (v918804 T') ∈ B.w878712.v460018 (v504839 B 𝔩) (B.π (v918804 T)) := by
  obtain ⟨n, e, s⟩ := w401895 a h
  obtain ⟨d1, d2, d3⟩ := ((d g _ _ _ B.w979631).2 _ n.1).2 _ n.2.1
  exact ⟨d1.1 n, e.trans (congrArg _ d3), fun T' u => d2.le ⟨_, s T' u, rfl⟩⟩
theorem w675808 (s : w228282.w642562.w886607 𝔲) (h : T ∈ w982834 g r) : v504839 B (w228282.w240665 𝔲 T) = B.w878712.v804134 (B.π (v918804 T)) := by
  rw [v504839, w781956 a s h, ((d g _ _ _ B.w979631).2 (v918804 T) h.2).1]
theorem w167814 (h : T ∈ w982834 g r) {y} (hy : y ∈ B.w878712.X) :
    ∃ T', B.π (v918804 T') = y ∧ ∀ 𝔩, w228282.w496948 𝔩 T → y ∈ B.w878712.v460018 (v504839 B 𝔩) (B.π (v918804 T)) → T' ∈ w228282.v460018 𝔩 T := by
  obtain ⟨τ, s, rfl⟩ := B.w979631.2.2.2.2.1.surjOn hy
  obtain ⟨T', rfl, k⟩ := lift a h s
  refine ⟨T', rfl, fun 𝔩 n u => k 𝔩 n ?_⟩
  obtain ⟨τ, v, e⟩ := (((d g _ _ _ B.w979631).2 (v918804 T) h.2).2 _ (w557810 a n.2.1)).2.1.ge u
  rwa [← B.w979631.2.2.2.2.1.injOn v.1 s e]
theorem w997254 (h : w496948 l x) : B.E.w496948 (w384715 l) (B.v687841 x) ∧ (∀ z ∈ v460018 l x, B.v687841 z ∈ B.E.v460018 (w384715 l) (B.v687841 x)) ∧
    ∀ y ∈ B.E.v460018 (w384715 l) (B.v687841 x), ∃ z ∈ v460018 l x, B.v687841 z = y := by
  obtain ⟨n, -, s⟩ := w015639 (B := B) a d h.1
  refine ⟨w733777 h.2 ((w578466 B.w938532).w831843 h.2.1 (by rwa [w775123])), fun z u => ⟨u.2.1, w442435.ge ⟨u.2.2, w954870.2 ?_⟩⟩, fun y u => ?_⟩
  · rw [Pi.sub_comp, w775123, w775123]; exact (s _ u.1).2
  · obtain ⟨y, y', rfl⟩ := w738141 B.e y
    have v := ((B.w938532.2.1 _ _).1 u.1).1
    obtain ⟨T', rfl, k⟩ := w167814 a d h.1.1 v
    have w := w954870.1 (w442435.le u.2).2
    rw [Pi.sub_comp, w775123, w578995] at w
    exact ⟨(T', y'), ⟨k _ h.1 ⟨v, w⟩, w208748 inf_le_left u⟩, rfl⟩
theorem w724533 (s : w228282.w642562.w886607 𝔲) (h : x ∈ B.X r) : w457948 (w240665 𝔲 x) x = w228282.w457948 (w228282.w240665 𝔲 x.1 ⊓ o153732 g r) x.1 + B.E.sd (B.v687841 x) := by
  have := (w578466 B.w938532).v804134 (y := B.v687841 x) (w775123 (x := x) ▸ w760036 h.1)
  rw [w775123, ← w675808 a d s h.1] at this
  rw [w796677 a (w676723 a s h.1).2.1, show w384715 (w240665 𝔲 x) = B.E.v804134 (B.v687841 x) from inf_eq_left.2 this]
  rfl
variable (y : w037870)
include y
theorem w305357 (h : w228282.w496948 𝔩 T) (h' : w228282.w496948 𝔨 T) :
    B.w878712.w457948 (v504839 B (𝔩 ⊓ 𝔨)) (B.π (v918804 T)) = B.w878712.w457948 (v504839 B 𝔩 ⊓ v504839 B 𝔨) (B.π (v918804 T)) := by
  obtain ⟨n, e, -⟩ := (a.l.w077218 g r _ _ h).2.2.2.1 _ h'
  obtain ⟨n', -, s⟩ := w015639 (B := B) a d n
  refine le_antisymm (w177861 (le_inf (w203105 inf_le_left) (w203105 inf_le_right)))
    ((y.w497427 _ _ _ (w733777 (w015639 a d h).1 (w015639 a d h').1)).2.1 _ n' fun v u => ?_).1
  obtain ⟨T', rfl, k⟩ := w167814 a d h.1 u.1
  exact s T' (e.ge ⟨k _ h (w208748 inf_le_left u), k _ h' (w208748 inf_le_right u)⟩)
theorem w618546 (h : w228282.w496948 𝔩 T) (s : w228282.w642562.w886607 𝔲) : w228282.w457948 (w228282.w240665 𝔲 T) T = w228282.w457948 (w228282.w240665 𝔲 T ⊓ o153732 g r) T + B.w878712.sd (B.π (v918804 T)) ∧
    w228282.w457948 (𝔩 ⊓ w228282.w240665 𝔲 T) T = w228282.w457948 (𝔩 ⊓ w228282.w240665 𝔲 T ⊓ o153732 g r) T + B.w878712.w457948 (v504839 B 𝔩 ⊓ B.w878712.v804134 (B.π (v918804 T))) (B.π (v918804 T)) := by
  have m := (w676723 a s h.1).w831843 a.l
  rw [w063846.sd, ← w675808 a d s h.1, ← w305357 a d y h m]
  exact ⟨(w015639 a d m).2.1, (w015639 a d (w896810 a h m)).2.1⟩
theorem w060120 (B : w892357 g) (h : w228282.w496948 𝔩 T) (w : T' ∈ w228282.v460018 𝔩 T) (u : v482476 g 𝔲 ≤ 𝔩) (u' : v482476 g w036708 ≤ 𝔩) :
    w228282.w457948 (w228282.w240665 w036708 T' ⊓ o153732 g r) T' + w228282.w457948 (𝔩 ⊓ w228282.w240665 𝔲 T ⊓ o153732 g r) T =
      w228282.w457948 (w228282.w240665 𝔲 T ⊓ o153732 g r) T + w228282.w457948 (𝔩 ⊓ w228282.w240665 w036708 T' ⊓ o153732 g r) T' := by
  obtain ⟨n, -, s⟩ := w015639 (B := B) a d h
  have e1 := w707266 a h w u u'
  have e2 := w183972 y n (s T' w)
  have w694113 := w618546 (B := B) a d y h (w117698 a fun A v => h.2.1 A (u v)).2
  have w033666 := w618546 (B := B) a d y ((a.l.w077218 g r 𝔩 T h).2.1 T' w).1 (w117698 a fun A v => h.2.1 A (u' v)).2
  omega
end
open w892357

theorem w910872 (a : w481439) (y : w037870) (d : w262357) : w436873 := fun g r B => by
  refine ⟨fun 𝔲 s x h => ?_, fun l x => ⟨fun h => ⟨⟨h.1.w831843 a.l, w115923 h.2⟩, fun z => and_congr h.1.w784722
    ⟨fun u => ⟨u.1, h.2.2.1, by simpa using add_mem u.2 h.2.2.2⟩, fun u => ⟨u.1, sub_mem u.2.2 h.2.2.2⟩⟩⟩, fun h =>
    ⟨⟨w228282.w529582 _ h.1.1, h.2.1, by simp⟩, fun z u => w579889 u.1.1 u.2.1, fun z u => ?_, fun k h' => ?_⟩⟩⟩
  · obtain ⟨m, n, e, -⟩ := ((a.l.w556812 g r).2.2 _ h.1).2.2.2.2.2 𝔲 s
    refine ⟨⟨m, w958473 (w105584 h)⟩, ⟨n, w536226 (w105584 h)⟩, ?_, ?_⟩
    · rw [w796677 a n.2.1, w384715, bot_inf_eq, w664912, inf_eq_left.2 (w117698 a n.2.1).1]; exact e
    · rw [w724533 a d s h, (w401895 a (m.w831843 a.l)).2.1, w781956 a s h.1, w810138.sd]; omega
  · obtain ⟨n, e, -⟩ := (a.l.w077218 g r _ _ h.1).2.1 _ u.1
    obtain ⟨f1, f2, -⟩ := w997254 a d h
    have m := ((y.w497427 _ _ _ f1).1 _ (f2 z u)).2
    have m' := w500814 a h.1 u.1
    refine ⟨⟨n, ((y.w497427 _ _ _ h.2).1 _ u.2).1⟩, Set.ext fun w => and_congr (by rw [e]) (and_congr_right fun _ =>
      ⟨fun v => by simpa using add_mem v u.2.2, fun v => by simpa using sub_mem v u.2.2⟩),
      by rw [w796677 a h.1.2.1, w796677 a h.1.2.1, m, m'], fun 𝔲 v => ?_⟩
    have s := (w117698 a fun A t => h.1.2.1 A (v t)).2
    rw [w724533 a d s (w579889 u.1.1 u.2.1), w724533 a d s (w579889 h.1.1 h.2.1), w796677 a h.1.2.1,
      w796677 a (l := l ⊓ w240665 𝔲 x) fun A t => h.1.2.1 A t.1]
    have e1 : _ + w228282.w457948 ((l ⊓ w240665 𝔲 x).1 ⊓ o153732 g r) x.1 = _ := w060120 a d y B h.1 u.1 v v
    have e2 := w183972 y f1 (f2 z u)
    have w694113 := w228282.w177861 (inf_le_inf_right (o153732 g r) (inf_le_left (a := l.1) (b := w228282.w240665 𝔲 z.1))) z.1
    have w033666 := w177861 (y := B.v687841 z) (inf_le_left (a := w384715 l) (b := B.E.v804134 (B.v687841 z)))
    have w574061 : B.E.w457948 (w384715 (l ⊓ w240665 𝔲 x)) (B.v687841 x) ≤ B.E.w457948 (w384715 l ⊓ B.E.v804134 (B.v687841 x)) (B.v687841 x) :=
      w177861 (le_inf (w921753 inf_le_left) fun _ t => t.1.2)
    omega
  · obtain ⟨n, e⟩ := w718281 a h h'
    obtain ⟨f1, f2, w207706⟩ := w997254 a d h
    obtain ⟨g1, g2, w731638⟩ := w997254 a d n
    have e1 : w228282.w457948 ((l ⊓ k).1 ⊓ o153732 g r) x.1 ≤ _ := w228282.w177861 (inf_le_inf_right (o153732 g r) (inf_le_left (a := l.1) (b := k.1))) x.1
    have e2 := w177861 (y := B.v687841 x) (w921753 (inf_le_left (a := l) (b := k)))
    have q : ∀ T, w228282.w496948 l.1 T → w228282.w496948 k.1 T → (w228282.v460018 l.1 T ∩ w228282.v460018 (o153732 g r) T ⊆ w228282.v460018 k.1 T ↔
        w228282.w457948 (l.1 ⊓ o153732 g r) T ≤ w228282.w457948 ((l ⊓ k).1 ⊓ o153732 g r) T) := fun T s t => by
      obtain ⟨s', e, -⟩ := (a.l.w077218 g r _ _ s).2.2.2.1 _ (w174443 a s.1)
      rw [← e, ((a.l.w077218 g r _ _ s').2.2.2.1 _ t).2.2.2.1, inf_right_comm]; rfl
    rw [w796677 a h.1.2.1, w796677 a n.1.2.1]
    refine ⟨n, e, by omega, fun s => add_le_add ((q _ h.1 h'.1).1 fun T u => (@s (T, x.2) ⟨u.1, ?_⟩).1)
      ((y.w497427 _ _ _ f1).2.1 _ g1 fun v u => ?_).1, fun s z u => ?_⟩
    · have := ((w015639 (B := B) a d (w174443 a h.1.1)).2.2 T u.2).2
      rw [show v504839 B (o153732 g r) = ⊥ from le_bot_iff.1 fun b t => B.w979631.1 (((LieSubalgebra.mem_bot _).1
        (w677354 a (w868578 (w767417 a) t))).trans B.ρ.map_zero.symm), w058938] at this
      rw [show B.v687841 (T, x.2) = B.v687841 x from congrArg (w234091.v780494 B.e · x.2) (sub_eq_zero.1 this)]
      exact ⟨h.2.1, by simp⟩
    · obtain ⟨z, t, rfl⟩ := w207706 v u
      exact g2 z (e.ge ⟨t, s t⟩)
    · have v := (((y.w497427 _ _ _ g1).2.1 _ f1 (w208748 (w921753 inf_le_left))).2 (by omega)).ge (f2 z u)
      obtain ⟨w, t, c⟩ := w731638 _ v
      obtain ⟨t1, t2⟩ := e.le t
      obtain ⟨n1, c1, -⟩ := (a.l.w077218 g r _ _ h.1).2.1 _ t1.1
      obtain ⟨w570428, c2, -⟩ := (a.l.w077218 g r _ _ h'.1).2.1 _ t2.1
      refine ⟨c2.le ((q _ n1 w570428).2 (by rw [w500814 a h.1 t1.1, w500814 a n.1 t.1]; omega) ⟨c1.ge u.1, w270784 a t.1.1 u.1.1
        (B.w979631.2.2.2.2.1.injOn u.1.1.2 t.1.1.2 ?_)⟩), c ▸ t2.2⟩
      exact w775123.symm.trans (c ▸ w775123)

theorem w839349 (a : w481439) (d : w262357) : w291254 := fun g r B l x k h e => by
  have e' : ∀ w, w ∈ w398963 k ↔ w234091.v780494 B.e 0 w ∈ w398963 l.2 := fun w => by
    simp only [w990276, e, w853860, show ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (0 : w295602 B.w878712.n ℝ) = 0 from fun φ => funext fun _ => φ.map_zero]
  have n : B.D.w496948 k x.2 := ⟨(w579889 h.1.1 h.2.1).2, fun b u c v => (e _).2 (by
    simpa only [B.w938532.1, w560952, mulVec_zero] using h.2.2.1 _ ((e b).1 u) _ ((e c).1 v)), fun b u => (e' _).2 (by
    simpa only [v687841, B.w938532.1, w560952, mulVec_zero] using w922871 h.2.2.2 _ ((e' _).1 (w663332 u)))⟩
  obtain ⟨n', m, -⟩ := w015639 (B := B) a d h.1
  have := w466517 (W := w398963 (w384715 l) ⊓ B.E.pp (B.v687841 x)) (W₁ := w398963 (v504839 B l.1) ⊓ B.w878712.pp (B.π (w228282.v918804 x.1))) (W₂ := w398963 k ⊓ B.D.pp x.2)
    (LinearMap.funLeft ℝ ℝ (B.e ∘ .inl)) (LinearMap.funLeft ℝ ℝ (B.e ∘ .inr))
    (fun w u => ⟨(w954870 (w := w)).1 (w442435.le u.1).2, w775123 (x := x) ▸ (w578466 B.w938532).pp u.2⟩) fun w u v => ⟨by
      obtain ⟨b, c, rfl⟩ := w738141 B.e w
      obtain rfl : b = 0 := (w578995 b c).symm.trans v
      have := (w075962 B.w938532).pp u.2
      rw [v687841, w349374, w349374] at this
      show w234091.v780494 B.e 0 c ∘ (B.e ∘ .inr) ∈ _
      rw [w349374]; exact ⟨(e' c).2 (w442435.le u.1).1, this⟩, w588756 v⟩
  rw [w396689 (w997254 a d h).1, w396689 n', w396689 n] at this
  exact ⟨n, by rw [w796677 a h.1.2.1]; omega⟩

theorem w388535 (a : w481439) (y : w037870) : w930873 := fun g r B => by
  obtain ⟨m1, w066881, -⟩ := a.l.w269173 g r
  refine ⟨fun l x h => ?_, fun P c₀ c N p => ?_⟩
  · obtain ⟨N, u⟩ := m1 l.1
    obtain ⟨N', v⟩ := (y.w924829 _ _ _ h.2).1
    exact ⟨max N N', w228282.w622667 u (le_max_left _ _), N', le_max_right _ _, v⟩
  · obtain ⟨𝒩, f, k⟩ := w066881 c N p
    refine ⟨𝒩 ×ˢ ⋃ N' ∈ Set.Iic N, {U | B.E.v699124 U N' ∧ ∃ y, B.E.v035323 P c y ∧ B.E.w496948 U y},
      f.prod ((Set.finite_Iic N).biUnion fun N' _ => y.find _ P c N' p), fun l x u ⟨s, N', s', t⟩ => ?_⟩
    obtain ⟨w456038, w475049⟩ := k l.1 x.1 u.1 s
    refine ⟨fun h => ⟨w456038 h.1, Set.mem_biUnion s' ⟨t, _, u.2.2, w115923 h.2⟩⟩, fun h => ?_⟩
    obtain ⟨𝔩, v1, v2, v3, w490815⟩ := w475049 h.1
    exact ⟨(𝔩, l.2), ⟨v1, Set.mem_biUnion s' ⟨t, _, u.2.2, h.2⟩⟩, v2, rfl, ⟨v3, h.2⟩, w490815⟩

theorem w018556 (a : w481439) (y : w037870) (d : w262357) : w918717 := by
  rintro g r B E' e' h l 𝔮 w271382 𝔲 w200115 t x ⟨T', y'⟩ s u q ⟨n, w, q', w', p⟩
  change w295602 B.E.n ℝ at y'
  dsimp only at w q' w' p
  have w570428 := ((y.w497427 _ _ _ n.2).1 _ w').1
  have w020316 := w331125 w'.1 p
  refine ⟨?_, (w183972 y n.2 w').trans (by rw [w020316, add_zero]), fun x'' v =>
    w368564 y w570428 ⟨v.2.2.2.1.1, by simpa using sub_mem v.2.2.2.1.2 w'.2⟩ p v.2.2.2.2⟩
  have u₁ := s.le.2.2.2.trans inf_le_right
  obtain ⟨c₁, s₁⟩ := w117698 a fun A v => n.1.2.1 A (u₁ v)
  have s₀ := (w117698 a fun A v => n.1.2.1 A (u v)).2
  have n1 := ((a.l.w077218 g r _ _ n.1).2.1 _ w).1
  have m := (w676723 a s₀ n.1.1).w831843 a.l
  obtain ⟨p1, -, p2⟩ := w015639 (B := B) a d n.1
  have e1 := (a.l.w536013 g r _ _ _ _ _ _ _ s u q w q').1
  have e2 := w707266 a n.1 w u u₁
  have w694113 : _ + w228282.w457948 ((l ⊓ w240665 𝔲 x).1 ⊓ o153732 g r) x.1 = _ := w060120 a d y B n.1 w u u₁
  have w033666 := (w618546 (B := B) a d y n1 s₁).2
  have w574061 : _ ≤ w228282.w457948 (l.1 ⊓ w228282.w240665 w200115 T' ⊓ o153732 g r) T' := (((a.l.w556812 g r).2.2 _ w.1).2.2.2.2.2 _ s₁).2.2.1.ge.trans
    (w228282.w177861 (le_inf (le_inf u₁ le_sup_right) c₁) T')
  have G : B.v687841 x ∘ w234091.v780494 e' (B.e ∘ .inl) id = w234091.v780494 e' (B.π (w228282.v918804 x.1)) (B.v687841 x) := by rw [w853860, w775123]; rfl
  have w979360 := (h.2.1 _ _).2 ⟨p1.1, n.2.1⟩
  have G2 := (h.2.1 _ _).2 ⟨w760036 w.1, w'.1⟩
  have w779923 := fun V => w349729 (V := V) (w226099 h (w578466 B.w938532)) (w075962 h) (fun i => w682564 i) n.2.1 (G ▸ w979360)
  rw [G] at w779923
  have w727708 := w183972 y (w733777 ((w578466 h).w831843 w979360 (by rwa [w578995])) ((w075962 h).w831843 w979360 (by rw [w349374]; exact n.2)))
    ⟨G2, w442435.ge ⟨w954870.2 (by rw [Pi.sub_comp, w578995, w578995]; exact (p2 _ w).2), w954870.2 (by rw [Pi.sub_comp, w349374, w349374]; exact w'.2)⟩⟩
  have w586233 : E'.sd (w234091.v780494 e' (B.π (w228282.v918804 x.1)) (B.v687841 x)) = B.E.sd (B.v687841 x) := by
    simpa only [w063846.sd, w601501, Submodule.comap_top, top_inf_eq] using w779923 ⊤
  rw [w779923, w586233, w076223 (y := w234091.v780494 e' (B.π (w228282.v918804 T')) y') fun v b c => by
    obtain ⟨b, b'⟩ := w442435.le b
    have w747348 := w954870.1 (w156905.2 ((w578466 h).v804134 (by rw [w578995]; exact w760036 w.1)) b')
    have w583709 := w954870.1 (w156905.2 ((w075962 h).v804134 (by rw [w349374]; exact w'.1)) b')
    have c1 := (w578466 h).pp c
    have c2 := (w075962 h).pp c
    rw [w578995] at w747348 c1
    rw [w349374] at w583709 c2
    exact w588756 (w058938.le (w860677 (w536226 (w760036 w.1)) (w733777 (w015639 a d n1).1 (w115923 (w958473 (w760036 w.1)))) bot_le
      (by omega) (w442435.ge ⟨w954870.1 (w442435.le b).1, w747348⟩) c1)) (w058938.le (w860677 (w536226 w'.1)
      (w733777 w570428 (w115923 (w958473 w'.1))) bot_le (by omega) (w442435.ge ⟨w954870.1 (w442435.le b).2, w583709⟩) c2)),
    show w601501 (w234091.v780494 e' (B.e ∘ .inl) id) (w601501 (e' ∘ .inl) (v504839 B l.1) ⊓ w601501 (e' ∘ .inr) l.2) = w384715 l from Submodule.ext fun b => by
      show (b ∘ w234091.v780494 e' (B.e ∘ .inl) id) ∘ (e' ∘ .inl) ∈ v504839 B l.1 ∧ (b ∘ w234091.v780494 e' (B.e ∘ .inl) id) ∘ (e' ∘ .inr) ∈ l.2 ↔ _
      rw [w853860, w578995, w349374]; exact and_comm] at w727708
  have w734877 : B.E.w457948 (w384715 (l ⊓ w240665 𝔲 x)) (B.v687841 x) = B.E.w457948 (w384715 l ⊓ B.E.v804134 (B.v687841 x)) (B.v687841 x) := by
    refine le_antisymm (w177861 (le_inf (w921753 inf_le_left) fun _ t => t.1.2)) (w914503 fun v b c => ?_)
    obtain ⟨b, b'⟩ := w442435.le b
    have w747348 := w954870.1 (w156905.2 ((w578466 B.w938532).v804134 (by rw [w775123]; exact p1.1)) b')
    have c1 := (w578466 B.w938532).pp c
    rw [w775123] at w747348 c1
    rw [← w675808 a d s₀ n.1.1] at w747348
    exact w442435.ge ⟨w442435.ge ⟨(w442435.le b).1, b'⟩, w954870.2 (w860677 (w015639 a d (w896810 a n.1 m)).1 (w733777 p1 (w015639 a d m).1)
      (le_inf (w203105 inf_le_left) (w203105 inf_le_right)) (w305357 a d y n.1 m).ge (w442435.ge ⟨w954870.1 (w442435.le b).2, w747348⟩) c1)⟩
  have w089285 : w457948 (B := B.up h) (w240665 w200115 (T', y')) (T', y') = w228282.w457948 (w228282.w240665 w200115 T' ⊓ o153732 g r) T' + E'.sd (w234091.v780494 e' (B.π (w228282.v918804 T')) y') :=
    w724533 (B := B.up h) a d s₁ ⟨w.1, w'.1⟩
  rw [w089285, w724533 a d s₀ (w579889 n.1.1 n.2.1), w796677 a (l := l ⊓ w240665 𝔲 x) fun A t => n.1.2.1 A t.1]
  omega
end w175273.L
