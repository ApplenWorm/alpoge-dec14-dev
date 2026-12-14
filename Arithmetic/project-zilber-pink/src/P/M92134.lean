import P.M87606
import P.M24192
import P.M11044

set_option autoImplicit false
noncomputable section
namespace w175273.T
open Matrix Complex w581521 w581521.L w581521.w234091 w581521.w234091.w544874 w581521.w234091.w236753 w228282.LT.w605654 w892357
open w810138 (v460876 w300491 w613553 w238469 w467740 w499241)
open w228282 (w496204 w228578 w769232 w155687 low w982834 v918804)
open w228282.w753698 (w682522 w097241 w410701 w177391 w015647 w592851)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w264034 {R : Type} [CommRing R] (A B : v460876 (g + r) R) : w769232 (w496204 A B) = w603763 g R (w769232 A, w769232 B) := w692888 fun u v => by
  have w899098 : ∀ u, Sum.map (Fin.castAdd (r + r)) (Fin.castAdd (r + r)) (w228282.w694113 g g u) = w950498 g r g r
      (Sum.map (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
    rintro ((a | a) | (a | a)) <;> simp [w228282.w694113, w011139, w781089, w202190, w180451]
  rw [w769232, submatrix_apply, w899098, w899098, w580255]
  rcases u with u | u <;> rcases v with v | v <;> rfl
def w587391 (R : Type) [CommRing R] : v460876 (g + r) R →ₗ[R] v460876 ((g + g) + (r + r)) R :=
  ⟨⟨w496204 0, fun A B => by rw [w682522, add_zero]⟩, fun c A => by rw [w410701, smul_zero]; rfl⟩
def w043605 : v460876 (g + r) ℚ →ₗ⁅ℚ⁆ v460876 ((g + g) + (r + r)) ℚ where
  toLinearMap := w587391 ℚ
  map_lie' {A B} := show w496204 0 (A * B - B * A) = w496204 0 A * w496204 0 B - w496204 0 B * w496204 0 A by
    rw [w600590, w600590, w097241, sub_self]
theorem w720925 (A : v460876 (g + r) ℚ) : w228282.toC (w043605 A) = w496204 0 (w228282.toC A) :=
  (w228282.w753698.w320275 0 A).trans (congrArg (w496204 · _) (Matrix.map_zero _ Rat.cast_zero))
theorem w366244 (𝔩 : w810138.Lie (g + r)) : w228282.v015092 (𝔩.map w043605) = (w228282.v015092 𝔩).map (w587391 ℂ) := by
  rw [w228282.v015092, w228282.v015092, Submodule.map_span, Set.image_image]
  exact congrArg _ ((Set.image_image _ _ _).trans (Set.image_congr' w720925))
theorem w256879 (𝔩 : w810138.Lie (g + r)) (s T : w300491 (g + r)) : w228282.w457948 (𝔩.map w043605) (w228578 s T) = w228282.w457948 𝔩 T := by
  let β : w300491 (g + r) →ₗ[ℂ] w300491 ((g + g) + (r + r)) := (reindexLinearEquiv ℂ ℂ (w228282.w573246 g r g r) (w228282.w573246 g r g r)).toLinearMap ∘ₗ
    ⟨⟨fun Δ => fromBlocks 0 0 0 Δ, fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
  have : w228282.w481299 (𝔩.map w043605) (w228578 s T) = (w228282.w481299 𝔩 T).map β := by
    rw [w228282.w753698.w333653, w228282.w753698.w333653, w366244, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (w228282.w753698.w782331 s T))
  exact (congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) this).trans (Submodule.equivMapOfInjective β
    (fun _ _ h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) _).finrank_eq.symm
theorem w298348 {A B : v460876 (g + r) ℚ} (a : w155687 A) (b : w155687 B) :
    w238469 (A * B - B * A) ∧ ∀ j, (A * B - B * A) *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j := ⟨w133299 a.1 b.1, fun j => by
  obtain ⟨-, c, a⟩ := a
  obtain ⟨-, d, b⟩ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self, zero_smul]⟩
def w178813 (g r : ℕ) : w810138.Lie (g + r) where
  carrier := {A | w238469 A ∧ ∀ j, A *ᵥ low ℚ g j = (0 : ℚ) • low ℚ g j}
  zero_mem' := ⟨(w660852 _ ℚ).zero_mem, fun j => by rw [zero_mulVec, zero_smul]⟩
  add_mem' a b := ⟨(w660852 _ ℚ).add_mem a.1 b.1, fun j => by rw [add_mulVec, a.2, b.2, zero_smul, add_zero]⟩
  smul_mem' c _ a := ⟨(w660852 _ ℚ).smul_mem c a.1, fun j => by rw [smul_mulVec, a.2, zero_smul, smul_zero]⟩
  lie_mem' a b := w298348 ⟨a.1, 0, a.2⟩ ⟨b.1, 0, b.2⟩
theorem w470974 {A : v460876 (g + r) ℚ} (a : A ∈ w178813 g r) : w155687 (w043605 A) :=
  ⟨w177391.2 ⟨(w660852 _ ℚ).zero_mem, a.1⟩, 0, (w015647 0).2 ⟨(w178813 g r).zero_mem.2, a.2⟩⟩
theorem w105584 (B : w892357 g) {x : B.P r} (m : x.1 ∈ w982834 g r) : B.v687841 x ∈ B.E.X ↔ x.2 ∈ B.D.X :=
  (B.w938532.2.1 _ _).trans (and_iff_right (B.w979631.2.2.2.2.1.1 m.2))
theorem w000481 {B : w892357 g} {𝔩 : w810138.Lie (g + r)} {a : w295602 B.E.n ℚ} :
    a ∈ Submodule.span ℚ {a : w295602 B.E.n ℚ | ∃ A ∈ 𝔩, w769232 A = B.ρ fun i => a (B.e (.inl i))} ↔
      ∃ A ∈ 𝔩, w769232 A = B.ρ fun i => a (B.e (.inl i)) := ⟨fun h => by
  induction h using Submodule.span_induction with
  | mem a h => exact h
  | zero => exact ⟨0, zero_mem _, (map_zero B.ρ).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨A, u, v⟩ := h
    obtain ⟨A', u', v'⟩ := h'
    exact ⟨A + A', add_mem u u', (congrArg₂ (· + ·) v v').trans (map_add B.ρ _ _).symm⟩
  | smul c a _ h =>
    obtain ⟨A, u, v⟩ := h
    exact ⟨c • A, 𝔩.smul_mem c u, (congrArg (c • ·) v).trans (map_smul B.ρ _ _).symm⟩, fun h => Submodule.subset_span h⟩

variable (l : w228282.w326116)
include l
theorem w582161 {A : v460876 (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : v460876 (g + r) ℚ | w155687 A ∧ w769232 A = 0} ↔ w155687 A ∧ w769232 A = 0 := by
  obtain ⟨𝔭, h, -⟩ := (l.w556812 g r).2.1
  have q := (l.w057649 g r).1 ℚ
  let W : w810138.Lie (g + r) :=
    { carrier := {A | w155687 A ∧ w769232 A = 0}
      zero_mem' := ⟨(h _).1 (zero_mem _), rfl⟩
      add_mem' := fun a b => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), (congrArg₂ (· + ·) a.2 b.2).trans (add_zero _)⟩
      smul_mem' := fun c _ a => ⟨(h _).1 (𝔭.smul_mem c ((h _).2 a.1)), (congrArg (c • ·) a.2).trans (smul_zero _)⟩
      lie_mem' := fun {A B} a b => ⟨(h _).1 (𝔭.lie_mem ((h _).2 a.1) ((h _).2 b.1)), by
        obtain ⟨⟨s, c, t⟩, u⟩ := a
        obtain ⟨⟨s', c', t'⟩, -⟩ := b
        obtain ⟨a, v, S, z, -, rfl⟩ := ((l.w057649 g r).2.1 ℚ A (-c)).1 ⟨s, fun j => by rw [neg_neg, t]⟩
        obtain ⟨a', v', S', z', -, rfl⟩ := ((l.w057649 g r).2.1 ℚ B (-c')).1 ⟨s', fun j => by rw [neg_neg, t']⟩
        rw [(q _ 0 0 _ 0 _ 0 _ 0).2.2.1] at u
        rw [Ring.lie_def, (q _ _ 0 _ _ _ _ _ _).2.2.2.2 z z', (q _ 0 0 _ 0 _ 0 _ 0).2.2.1, u, mul_zero, zero_mul, sub_self]⟩ }
  exact ⟨fun m => (LieSubalgebra.lieSpan_le (K := W)).2 subset_rfl m, fun m => LieSubalgebra.subset_lieSpan m⟩
theorem w791618 {T : w300491 (g + r)} (h : T ∈ w982834 g r) : w228282.w496948 (w178813 g r) T ∧ ∀ T' ∈ w982834 g r, T' ∈ w228282.v460018 (w178813 g r) T := by
  have a := fun T h => ((l.w556812 g r).2.2 T h).1
  refine ⟨(((l.w556812 g r).2.2 T h).2.2.2.1 (w178813 g r) fun A a => ⟨a.1, 0, a.2⟩).2 fun A u => (LieSubalgebra.mem_normalizer_iff _ _).2
    fun B b => w298348 ((a T h).2.1 A u) ⟨b.1, 0, b.2⟩, fun T' h' => ⟨h', w228282.w753698.w101330.2 fun f => ?_⟩⟩
  have s := fun T h => ((a T h).2.1 _ (w228282.w753698.w101330.1 (a T h).2.2 f)).1
  have e : ∀ T ∈ w982834 g r, ∀ j, (w228282.w779923 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT j =>
    (w228282.w753698.w329511 _ _ j).2 fun y => by
      rw [Matrix.map_apply, (w228282.w753698.w329511 _ _ j).1 ((((l.w751528 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
  rw [Matrix.map_sub f f.map_sub]
  exact ⟨(w660852 _ ℚ).sub_mem (s _ h') (s _ h), fun j => by rw [sub_mulVec, e T h, e T' h', sub_self, zero_smul]⟩
theorem w491513 {T : w300491 (g + r)} (h : T ∈ w982834 g r) : w769232 (w228282.w779923 T) = (w810138.w040329 (v918804 T)).map ofReal := by
  rw [(l.w751528 g r T h).2.2.1]
  exact ((l.w057649 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1

variable {B B' : w892357 g} {B₂ : w892357 (g + g)} {E₂ : w063846} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.w878712.n → v460876 g ℤ} {b' : Fin B'.w878712.n → v460876 g ℤ} {b₂ : Fin B₂.w878712.n → v460876 (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ} (h : w779333 e e₂ b b' b₂ Λ)
include h
theorem w779333.v687841 {x : B.P r} {x' : B'.P r} (m : x.1 ∈ w982834 g r) (m' : x'.1 ∈ w982834 g r) :
    B₂.v687841 (r := r + r) (w228578 x.1 x'.1, v780494 e x.2 x'.2) = Λ.map (Int.cast : ℤ → ℝ) *ᵥ w426023 e₂ (B.v687841 x) (B'.v687841 x') := by
  have m₂ := (w505129 _ _).2 ⟨m, m'⟩
  have c : w810138.w040329 (v918804 (w228578 x.1 x'.1)) = w603763 g ℝ (w810138.w040329 (v918804 x.1), w810138.w040329 (v918804 x'.1)) := Matrix.map_injective ofReal_injective (by
    dsimp only
    rw [← w491513 l m₂, w787954 l.w751528 _ _ m₂, w264034, w491513 l m, w491513 l m', w888700 _ ofReal_zero])
  rw [h.m₂.w040329 (v918804 _) m₂.2, h.m.w040329 (v918804 _) m.2, h.m'.w040329 (v918804 _) m'.2, ← Prod.smul_mk, map_smul] at c
  exact (h.iff.2 ⟨smul_right_injective _ two_ne_zero c, rfl⟩).symm
theorem w779333.w861585 {y} (m : y ∈ E₂.X) : Λ.map (Int.cast : ℤ → ℝ) *ᵥ y ∈ B₂.E.X := by
  obtain ⟨a, d, a', d', rfl⟩ := w069986 (e₂ := e₂) y
  rw [w719340 h.p₂, w719340 B.w938532, w719340 B'.w938532] at m
  obtain ⟨τ, t, rfl⟩ := h.m.bij.2.2 m.1.1
  obtain ⟨τ', t', rfl⟩ := h.m'.bij.2.2 m.2.1
  obtain ⟨u, v, -⟩ := (l.w176739 g 0).2.1 τ t 0 0 isSymm_zero
  obtain ⟨u', v', -⟩ := (l.w176739 g 0).2.1 τ' t' 0 0 isSymm_zero
  rw [← v, ← v']
  exact h.v687841 l (x := (_, d)) (x' := (_, d')) u u' ▸ (w105584 B₂ ((w505129 _ _).2 ⟨u, u'⟩)).2 ((h.p.2.1 _ _).2 ⟨m.1.2, m.2.2⟩)
open Polynomial (C eval_add eval_mul eval_pow eval_C eval_X eval_ofNat) in
theorem w779333.den (G : w228282.w486896) (x : w037870) (w942729 : w481345) : ∃ c : ℕ, ∀ U N y, E₂.w496948 U y → E₂.v699124 U N →
    ∃ N' ≤ (N + 2) ^ c, B₂.E.v699124 (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨c, PP, hc, R⟩ := x.red E₂
  obtain ⟨a, ha⟩ := w942729 B₂.E
  choose C1 h1 using fun P : w473129 E₂.n => w006108.w120055 x.w120055 P hc
  obtain ⟨A, hA⟩ := (Set.finite_range fun p : _ × _ => (Λ p.1 p.2).natAbs).bddAbove
  obtain ⟨k, hk⟩ := w475849.v024928 ((C E₂.n * (C A * (C (PP.sup C1) * .X ^ 2)) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at hk
  refine ⟨k, fun U N y o d => ?_⟩
  obtain ⟨γ, hγ, P, hP, q⟩ := R y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (v286093.v159054 x.lv x.w599009 t o).1
  have s := w475849.mono (Y := PP.sup C1 * N ^ 2) (h1 P _ _ N q o' (v286093.w497516 t d)).1 (by gcongr; exact Finset.le_sup hP)
  obtain ⟨N', nb, w807418⟩ := (ha _ (E₂.n * (A * (PP.sup C1 * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (w475849.v777704 s fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (v286093.w680328 _ _).symm, fun i => w475849.w236842 (fun j => by
      rw [← Int.natCast_natAbs]; exact_mod_cast hA ⟨(i, j), rfl⟩) v⟩))).1 _
    (h.w779527.w831843 (fun w => by rw [w439373, h.w059037]) (h.w861585 l o'.1) o')
  obtain ⟨η, i, j⟩ := h.v905798 G.f.w079153 G.f.w586532 x.lv (inv_mem hγ)
  refine ⟨N', nb.trans (hk _), ?_⟩
  convert v286093.w497516 i w807418 using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (w430843 γ⁻¹), show w430843 γ⁻¹ * w430843 γ = 1 from (w619373 γ).2, one_mulVec]
theorem w779333.v122109 (ρ' : B'.ρ = v153280 ℚ b') (ρ₂ : B₂.ρ = v153280 ℚ b₂) {x : B.P r} (hx : x ∈ B.X r) {k : B'.L r} {x'} (o : w496948 k x')
    (z : k.1 ≤ w178813 g r) : ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (w228578 x.1 z.1, v780494 e x.2 z.2)
      w496948 k₂ (j x') ∧ v460018 k₂ (j x') = j '' v460018 k x' ∧ w457948 k₂ (j x') = w457948 k x' := by
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin B₂.E.n) (Fin B'.E.n) ℤ, ∀ (R : Type) [CommRing R] w,
      β.map (Int.cast : ℤ → R) *ᵥ w = Λ.map Int.cast *ᵥ w426023 e₂ 0 w := ⟨Λ.submatrix id (e₂ ∘ .inr), fun R _ w => funext fun i => by
    simp [mulVec, dotProduct, ← e₂.sum_comp, w932835]⟩
  have w779527 : w725258 B'.E B₂.E (β.map Int.cast) := ⟨fun v w q => by
    rw [w439373, mulVecLin_apply, mulVecLin_apply, hβ, hβ] at q
    exact ((w584070 _ _ _ _).1 (h.inj q)).2, fun v w => by rw [hβ, hβ, hβ, ← h.w059037, w936440 h.p₂, mulVec_zero]⟩
  have w382937 : ∀ z : B'.P r, z.1 ∈ w982834 g r → B'.v687841 z ∈ B'.E.X → B₂.v687841 (r := r + r) (w228578 x.1 z.1, v780494 e x.2 z.2) ∈ B₂.E.X := fun z u v =>
    (w105584 B₂ ((w505129 _ _).2 ⟨hx.1, u⟩)).2 ((h.p.2.1 _ _).2 ⟨hx.2, (w105584 B' u).1 v⟩)
  have w072722 : ∀ w, ad B₂.E.L ℝ (B₂.v687841 (r := r + r) (w228578 x.1 x'.1, v780494 e x.2 x'.2)) *ᵥ (w343542 (β.map Int.cast) *ᵥ w) =
      w343542 (β.map Int.cast) *ᵥ (ad B'.E.L ℝ (B'.v687841 x') *ᵥ w) := fun w => by
    rw [w439373, hβ, hβ, h.v687841 l hx.1 o.1.1, ← h.w059037, w936440 h.p₂, mulVec_zero]
  have m₂ := (w505129 _ _).2 ⟨hx.1, o.1.1⟩
  have gb := @w787954 g r g r l.w751528
  refine ⟨(k.1.map w043605, k.2.map (β.map Int.cast).mulVecLin), ⟨⟨m₂, ?_, ?_⟩, w779527.w831843 w072722 (w382937 _ o.1.1 o.2.1) o.2⟩,
    Set.Subset.antisymm ?_ ?_, congrArg₂ (· + ·) ((congrArg (w228282.w457948 · _) (le_antisymm ?_ ?_)).trans (w256879 _ _ _))
      ((congrArg (B₂.E.w457948 · _) (le_antisymm ?_ ?_)).trans (w779527.w457948 w072722 (w382937 _ o.1.1 o.2.1)))⟩
  · rintro _ ⟨A, a, rfl⟩
    exact w470974 (z a)
  · rintro _ ⟨A, a, rfl⟩
    refine (w366244 _).ge ⟨_, o.1.2.2 A a, show w496204 0 _ = w228282.w779923 (w228578 _ _) * w228282.toC (w043605 A) - w228282.toC (w043605 A) * w228282.w779923 (w228578 _ _) from ?_⟩
    rw [gb _ _ m₂, w720925, w600590, w600590, w097241, mul_zero, zero_mul, sub_self]
  · rintro ⟨Z, y⟩ ⟨⟨m, u⟩, v, w⟩
    obtain ⟨Y, a, c⟩ := (w366244 _).le u
    replace c : w228282.w779923 Z = w496204 (0 + w228282.w779923 x.1) (Y + w228282.w779923 x'.1) := by rw [← w682522, ← gb _ _ m₂]; exact (eq_sub_iff_add_eq.1 c).symm
    obtain ⟨s, T, rfl⟩ := w228282.w753698.w683382 l.w751528 m c
    obtain ⟨y, y', rfl⟩ := w133794 e y
    obtain ⟨c1, c2⟩ := w592851 ((gb _ _ m).symm.trans c)
    obtain ⟨m1, w066881⟩ := (w505129 _ _).1 m
    obtain rfl : s = x.1 := w228282.w129794.w399674 (l.w751528 g r _ m1).1 (l.w751528 g r _ hx.1).1 (c1.trans (zero_add _))
    obtain ⟨t, ht, w368920⟩ := (w211200 _).le w
    rw [w439373, mulVecLin_apply, hβ, h.v687841 l hx.1 o.1.1, ← w005883 y, h.v687841 l (x := (x.1, y)) (x' := (T, y')) m1 w066881, ← mulVec_sub, w155990] at w368920
    obtain ⟨d1, rfl⟩ := (w584070 _ _ _ _).1 (h.inj w368920)
    obtain rfl : y = x.2 := ((w584070 _ _ _ _).1 (sub_eq_zero.1 d1.symm)).2
    exact ⟨(T, y'), ⟨⟨w066881, by rwa [c2, add_sub_cancel_right]⟩, (w105584 B' w066881).2 ((h.p.2.1 _ _).1 ((w105584 B₂ m).1 v)).2, ht⟩, rfl⟩
  · rintro _ ⟨y, ⟨⟨m, u⟩, v, w⟩, rfl⟩
    have m' := (w505129 _ _).2 ⟨hx.1, m⟩
    refine ⟨⟨m', (w366244 _).ge ⟨_, u, show w496204 0 _ = w228282.w779923 (w228578 _ _) - w228282.w779923 (w228578 _ _) by rw [gb _ _ m', gb _ _ m₂, w097241, sub_self]⟩⟩,
      w382937 y m v, (w211200 _).ge ⟨_, w, ?_⟩⟩
    rw [w439373, mulVecLin_apply, hβ, h.v687841 l hx.1 o.1.1, h.v687841 l hx.1 m, ← mulVec_sub, w155990, sub_self]
  · rintro _ ⟨⟨A, a, rfl⟩, c⟩
    exact ⟨A, ⟨a, (w582161 l).2 ⟨o.1.2.1 A a, congrArg Prod.snd (w170235
      (((w264034 0 A).symm.trans ((w582161 l).1 c).2).trans (map_zero _).symm))⟩⟩, rfl⟩
  · rintro _ ⟨A, ⟨a, c⟩, rfl⟩
    exact ⟨⟨A, a, rfl⟩, (w582161 l).2 ⟨w470974 (z a), (w264034 0 A).trans
      ((congrArg (fun C => w603763 g ℚ (0, C)) ((w582161 l).1 c).2).trans (map_zero (w603763 g ℚ)))⟩⟩
  all_goals
    have w983981 : ∀ (w : w295602 B'.E.n ℚ) (A : v460876 (g + r) ℚ), (w769232 (w043605 A) = B₂.ρ fun i => (β.map Int.cast *ᵥ w) (B₂.e (.inl i))) ↔
        w769232 A = B'.ρ fun i => w (B'.e (.inl i)) := fun w A => by
      obtain ⟨a, d, rfl⟩ := w133794 B'.e w
      obtain ⟨s, u, v⟩ := h.ex ℚ 0 0 a d
      rw [hβ, ← w910076 (e := B.e), u, w243096, w243096, ρ', ρ₂, v, map_zero, show w769232 (w043605 A) = _ from w264034 0 A, w170235.eq_iff,
        Prod.mk.injEq]
      exact and_iff_right rfl
  · rintro _ ⟨⟨w, a, rfl⟩, c⟩
    obtain ⟨_, ⟨A, u, rfl⟩, v⟩ := w000481.1 c
    exact ⟨w, ⟨a, w000481.2 ⟨A, u, (w983981 w A).1 v⟩⟩, rfl⟩
  · rintro _ ⟨w, ⟨a, c⟩, rfl⟩
    obtain ⟨A, u, v⟩ := w000481.1 c
    exact ⟨⟨w, a, rfl⟩, w000481.2 ⟨_, ⟨A, u, rfl⟩, (w983981 w A).2 v⟩⟩
omit h l

theorem v224196 (a : w481439) (x : w037870) (y : w281848) (l1 : w436873) : w616915 := by
  intro g r B B' B₂ e E₂ e₂ p p₂
  obtain ⟨b, -, m⟩ := w326895 B.w979631
  obtain ⟨b', ρ', m'⟩ := w326895 B'.w979631
  obtain ⟨b₂, ρ₂, m₂⟩ := w326895 B₂.w979631
  obtain ⟨Λ, h⟩ := w688832 p p₂ m m' m₂
  obtain ⟨c, hc⟩ := h.den a.l a.G x y.w942729
  refine ⟨fun z hz k z' o => ?_, c, fun G => ⟨_, hc G, fun 𝔥 z z' => and_congr_right fun u => ?_⟩⟩
  · obtain ⟨n, w⟩ := w791618 a.l o.1.1
    obtain ⟨o', w', c1, c2⟩ := (((l1 g r B').2 k z').2 o).2.2.2 (w178813 g r, ⊤) ⟨n, o.2.1, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
    have s : v460018 k z' ⊆ v460018 (w178813 g r, ⊤) z' := fun t u => ⟨w _ u.1.1, u.2.1, w889875⟩
    have := h.v122109 a.l ρ' ρ₂ hz o' inf_le_right
    rwa [w', Set.inter_eq_left.2 s, c1.antisymm (c2.1 s)] at this
  · obtain ⟨m1, w066881⟩ := (w505129 _ _).1 u.1
    refine and_congr ((w105584 B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (w105584 B m1) (w105584 B' w066881))).symm))
      (and_congr h.w779527.v121055 ?_)
    rw [h.v687841 a.l m1 w066881, ← w439373]
    exact h.w779527.v509008
end w175273.T
