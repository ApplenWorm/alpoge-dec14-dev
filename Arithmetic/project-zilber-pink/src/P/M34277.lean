import P.M96277
import P.M17883

set_option autoImplicit false
noncomputable section
namespace w228282.w311857
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w713244 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ w821985 ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := w129794.w094216
theorem w971400 {G : ℕ} {𝔩 : Lie G} {Y : v460876 G ℂ} : Y ∈ w228282.v015092 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  w713244 (U := 𝔩.toSubmodule)
theorem w978221 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : v460876 G ℚ) (Y : v460876 G ℂ) : (w228282.toC A * Y).map l = A * Y.map l :=
  w129794.w731311 l A Y
theorem w944517 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : v460876 G ℚ) (Y : v460876 G ℂ) : (Y * w228282.toC A).map l = Y.map l * A :=
  w129794.w562963 l Y A
theorem w436449 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : v460876 G ℚ) (Y : v460876 G ℂ) :
    (Y * w228282.toC A - w228282.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← w978221, ← w944517]
  ext; simp
theorem w551462 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem w666946 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : v460876 G R} (h : w238469 A) :
    w238469 (A.map f) := by
  have := congrArg (fun B : v460876 G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, w551462, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem w822328 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : v460876 G ℂ} (h : w238469 Y) : w238469 (Y.map l) := by
  have e : J (Fin G) ℂ = w228282.toC (J (Fin G) ℚ) := (w551462 (Rat.castHom ℂ)).symm
  have := congrArg (fun B : v460876 G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, w978221, w944517, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def v477196 (g r : ℕ) : Lie (g + r) where
  carrier := {A | w155687 A}
  zero_mem' := ⟨by simp [w238469], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold w238469 at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold w238469 at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold w238469 at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem w113878 {R : Type} [Field R] (S : w599178 r R) : v602622 (0 : R) 0 (0 : w772616 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨y, rfl⟩ := (w694113 g r).surjective j
  simp only [v602622, w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [w694113]
theorem w728194 {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : w599178 r R) :
    (v602622 (0 : R) 0 (0 : w772616 g r R) S).map f = v602622 (0 : R') 0 (0 : w772616 g r R') (S.map f) := by
  rw [w113878, w113878]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem w051246 {G : ℕ} (T S : w300491 G) : w805591 T * (fromBlocks 0 S 0 0 : v460876 G ℂ) * w073643 T = S := by
  simp [w805591, w073643, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem w782488 {G : ℕ} {T : w300491 G} (hT : T.IsSymm) {A : v460876 G ℂ} (h : w238469 A) : (w805591 T * A * w073643 T).IsSymm := by
  have e : w805591 T = (w073643 T)ᵀ * J (Fin G) ℂ := by
    simp [w805591, w073643, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def w351701 (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def w906326 (g r : ℕ) : w300491 r →ₗ[ℂ] w300491 (g + r) where
  toFun := v394629 g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [v394629]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [v394629]

theorem w888340 {T : w300491 (g + r)} (hT : T.IsSymm) : w457948 (v477196 g r) T = (g + r) * (g + r + 1) / 2 := by
  refine w129794.w056726 _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact w782488 hT (w666946 (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ w821985 ℂ (w351701 (g + r)) := w713244.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [w238469, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [w228282.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), w051246]

theorem w531370 (m1 : w819929) (𝔲 : Sub r) (T : w300491 (g + r)) : w457948 (v482476 g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : w599178 r ℚ, (w805591 T * (w228282.toC (v602622 0 0 (0 : w772616 g r ℚ) S) : v460876 (g + r) ℂ) : Matrix (Fin (g + r)) (w613553 (g + r)) ℂ) * w073643 T =
      w906326 g r (S.map Rat.cast) := fun S => by
    rw [w228282.toC, w728194 _ Rat.cast_zero, w113878, w051246]; rfl
  have e : (fun A : v460876 (g + r) ℚ => (w805591 T * w228282.toC A : Matrix (Fin (g + r)) (w613553 (g + r)) ℂ) * w073643 T) '' (v482476 g 𝔲 : Set (v460876 (g + r) ℚ)) =
      w906326 g r '' ((fun A : w599178 r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (w599178 r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (w906326 g r) := fun S S' h => by
    ext i j
    simpa [w906326, v394629] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [w457948, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact w129794.w474599 𝔲
theorem w980790 (m1 : w819929) (𝔲 : Sub r) (Y : v460876 (g + r) ℂ) :
    Y ∈ w228282.v015092 (v482476 g 𝔲) ↔ ∃ S ∈ w821985 ℂ 𝔲, Y = v602622 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : w599178 r ℂ), v602622 0 0 (0 : w772616 g r ℂ) S + t • v602622 0 0 0 S' = v602622 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : v602622 (0 : ℂ) 0 (0 : w772616 g r ℂ) 0 = 0 := by rw [w113878]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, w728194 _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact w971400.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, w713244.1 hS l, w728194 _ (map_zero l) S⟩

theorem w195752 {G : ℕ} {𝒮 : Set (Lie G)} {A : v460876 G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem w793261 (l1 : v804937) (m1 : w819929) (w894543 : w907858) (w258653 : w781981) : w008834 := by
  intro g r
  have w728920 : ∀ T ∈ w982834 g r, w238469 (v708981 (w040329 (v918804 T))) := fun T hT => w666946 ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ w982834 g r, w779923 T ∈ w228282.v015092 (v477196 g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (w779923 T) I).2 ⟨_, _, _, w728920 T hT,
      ((((w894543 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (w258653 g r T hT).2.2.1⟩
    refine w971400.2 fun l => ⟨w822328 l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ w224530 𝔥 ↔ T ∈ w982834 g r ∧ w779923 T ∈ w228282.v015092 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((w258653 g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((w258653 g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ w228282.v015092 𝔩 → Y ∈ w228282.v015092 𝔨 := fun h _ y =>
    w971400.2 fun l => h (w971400.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨v477196 g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, w888340 hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, w971400, w195752]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, w779923 T ∈ w228282.v015092 𝔥 → w228282.v804134 T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have w656176 : w779923 T ∈ w228282.v015092 (w228282.v804134 T) := w971400.2 fun l => w195752.2 fun 𝔥 h => w971400.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, w656176⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => w971400.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (w971400.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => w971400.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ v477196 g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [w436449]; exact 𝔥.lie_mem (w971400.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => w436449 l A _ ▸ w971400.1 (n.2.2 A hA) l
  · rw [w436449]; exact (𝔩.mem_normalizer_iff _).1 (n (w971400.1 w656176 l)) A hA
  · exact w971400.2 fun l => ⟨w971400.1 ((md' _ _).1 h).2 l, w971400.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => w971400.2 fun l => ⟨w971400.1 a l, w971400.1 (gp T' h') l⟩⟩
  have up : v482476 g 𝔲 ≤ v477196 g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [w238469], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : v460876 g ℂ) (v v' : w772616 g r ℂ) (S S' : w599178 r ℂ),
      v602622 I a v S - v602622 I a' v' S' = v602622 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, w182631⟩ := (w894543 g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left w656176⟩, ⟨hT, up, fun A hA => ?_⟩,
    w531370 m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [w228282.toC, w728194 _ Rat.cast_zero, (w258653 g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (w728920 T hT) (by simp [w238469])]
    exact (w980790 m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [w601501]⟩
  · obtain ⟨S, hS, e⟩ := (w980790 m1 𝔲 _).1 h
    rw [(w258653 g r T hT).2.2.1, (w258653 g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, w694113⟩ := e
    have t1 : v918804 T' = v918804 T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : w340883 T' = w340883 T := by
      ext i j
      simpa [v708981] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at w694113
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [w182631, ← w694113, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((w894543 g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (w713244.1 hS l)).apply i j)
    obtain ⟨w087246, w105579, w358612, w862949, -⟩ := (w894543 g r).2.1 (v918804 T) hT.2 (w340883 T) _ (p2.add hs)
    rw [← w182631] at w087246 w105579 w358612 w862949
    refine ⟨w087246, (w980790 m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(w258653 g r T hT).2.2.1, (w258653 g r _ w087246).2.2.1, sub, w105579, w358612, w862949, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem w985625 : w486896 → w228282.w819929 → w228282.w867821 → w228282.w907858 → w228282.w781981 → w228282.w008834 :=
  fun G m1 _ w894543 w258653 => w793261 G.f.w079153 m1 w894543 w258653

end w228282.w311857
