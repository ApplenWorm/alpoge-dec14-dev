module

public import P.M69642
public import P.M28661
public import P.M50779
public import P.M09312
public import P.M35296
public import P.M60539
public import P.M87874

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

theorem w026193 (R : Type) [CommRing R] {ι ι' κ : Type} (a : Matrix κ ι ℤ) (b : Matrix κ ι' ℤ) :
    w837720 R (Matrix.fromCols a b) = Matrix.fromCols (w837720 R a) (w837720 R b) := by
  ext i j
  cases j <;> rfl

theorem w362020 (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : w179921 ι κ = w051120 ℤ (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [w179921, w051120]

theorem w858472 (R : Type) [CommRing R] (ι κ : Type) [DecidableEq ι] [DecidableEq κ] :
    w837720 R (w179921 ι κ) = w051120 R (Sum.inl : ι → ι ⊕ κ) := by
  ext i j
  simp [w837720, w179921, w051120]

theorem w453328 {A : v746865} (P : Nat.Primes) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (A.pl P).T.w857491 1 ((A.pl P).T.o.pow κ) = ((A.pl P).T.o.pow κ).map (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) := by
  have hmem : (A.pl P).T.o.pow κ ∈ (A.pl P).T.C κ := (v556251.w891229 (T := (A.pl P).T) (ι := κ)).1.1
  have hP : ((P : ℕ) : ℤ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  rw [A.w282760 P _ hmem _ hP]
  have h1 : padicValInt (P : ℕ) ((P : ℕ) : ℤ) = 1 := padicValInt.self P.2.one_lt
  rw [h1]
  norm_num

theorem w933686 (T : v556251) {ι : Type} [Fintype ι] {B : T.Sub ι} (hB : B ≤ T.o.pow ι) :
    T.rel B (T.w857491 1 (T.o.pow ι)) ≠ ⊤ := by
  have h := (v556251.w891229 (T := T) (ι := ι)).1.w530617 (t := 1) zero_le_one
  refine ne_top_of_le_ne_top ?_ (T.w473026 hB _)
  rw [h]
  exact ENNReal.ofReal_ne_top

theorem w094897 {A : v746865} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.v857391 ((A.w199037 P S).map t) ≤ w322504.w553964 (M := (A.res P).M) ((A.red P S).map (w837720 _ t)) := by
  set T := (A.pl P).T with hT
  set u : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) with hu
  set S₂ : A.M.Sub (ι ⊕ κ) := S.w530411 ⊤ with hS₂
  have w158248 : ((P : ℕ) : ℚ) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hmem : T.o.pow κ ∈ T.C κ := (v556251.w891229 (T := T) (ι := κ)).1.1
  have w102701 : S₂.map (w837720 ℚ u) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [v747052.Sub.v186788]
    intro z _
    rw [v747052.Sub.v501117]
    refine ⟨Sum.elim 0 (((P : ℕ) : ℚ)⁻¹ • z), ?_, ?_⟩
    · rw [v747052.Sub.w509559]
      refine ⟨?_, ?_⟩
      · exact S.1.zero_mem
      · simp
    · rw [w026193, w015096]
      funext k
      simp only [Pi.add_apply, w830422, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, _root_.smul_zero,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, _root_.smul_smul]
      rw [Finset.sum_eq_single k]
      · simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Int.cast_natCast, mul_inv_cancel₀ w158248, _root_.one_smul]
      · intro b _ hb
        simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hb), smul_eq_mul,
          mul_zero, Int.cast_zero, zero_mul, _root_.zero_smul]
      · intro h
        exact absurd (Finset.mem_univ k) h
  have w451554 : w837720 (w637941 P) (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) = 0 := by
    ext i j
    simp only [w837720, Matrix.map_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  have w512847 : (A.red P S₂).map (w837720 (w637941 P) u) = (A.red P S).map (w837720 (w637941 P) t) := by
    rw [hS₂, A.w099784, v746865.w771813, hu, w026193, w451554, v747052.Sub.w182493,
      v747052.Sub.w679744, sup_bot_eq]
  have w338403 : (A.w199037 P S₂).map u = (A.w199037 P S).map t ⊔ T.w857491 1 (T.o.pow κ) := by
    rw [hS₂, A.w789482, v746865.w557385, hu, v747052.Sub.w182493, w453328]
  have key := (A.w738573 P u S₂).2
  rw [w102701, v746865.w771813, v746865.w557385, w512847, w338403] at key
  set Y := (A.w199037 P S).map t with w850221
  set Z := (A.red P S).map (w837720 (w637941 P) t) with w508491
  set w771126 := T.w857491 1 (T.o.pow κ) with w340954
  have hY : Y ≤ T.o.pow κ := v517067.w112036 t (A.w087250 P S).1.2.1
  have hπ : w771126 ≤ T.o.pow κ := T.w181628 1 zero_le_one _ hmem
  have w857782 : T.rel (T.o.pow κ) w771126 = T.rel (T.o.pow κ) (Y ⊔ w771126) + T.rel Y w771126 := by
    rw [T.rel_add le_sup_right (sup_le hY hπ), T.w899563]
  have hR1 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ =
      (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := (A.res P).M.rel_add bot_le le_top
  have f2 : T.rel (T.o.pow κ) w771126 ≠ ⊤ := w933686 T (le_refl (T.o.pow κ))
  have w446516 : (A.res P).M.rel (⊤ : (A.res P).M.Sub κ) ⊥ = T.rel (T.o.pow κ) w771126 := by
    have e1 : w322504.w553964 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) = T.v857391 (T.o.pow κ) := by
      rw [← v746865.w771813 P (A := A) (ι := κ), A.w884336, ← (A.w087250 P ⊤).2, v746865.w557385]
    have f1 := w322504.w306537 (M := (A.res P).M) (⊤ : (A.res P).M.Sub κ) ⊥
    rw [← ENNReal.toReal_eq_toReal_iff' f1 f2]
    exact e1
  have hb : T.rel (T.o.pow κ) (Y ⊔ w771126) ≠ ⊤ := ne_top_of_le_ne_top f2 (w857782 ▸ le_self_add)
  have hle : T.rel Y w771126 ≤ (A.res P).M.rel Z ⊥ := by
    have h : T.rel (T.o.pow κ) (Y ⊔ w771126) + T.rel Y w771126 ≤ T.rel (T.o.pow κ) (Y ⊔ w771126) + (A.res P).M.rel Z ⊥ := by
      calc T.rel (T.o.pow κ) (Y ⊔ w771126) + T.rel Y w771126 = (A.res P).M.rel ⊤ Z + (A.res P).M.rel Z ⊥ := by
            rw [← w857782, ← w446516, hR1]
        _ ≤ T.rel (T.o.pow κ) (Y ⊔ w771126) + (A.res P).M.rel Z ⊥ := by gcongr
    exact (ENNReal.add_le_add_iff_left hb).1 h
  exact ENNReal.toReal_mono (w322504.w306537 _ _) hle

theorem w219514 {A : v746865} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) :
    (A.pl P).T.w857491 1 ((A.pl P).T.o.pow ι) ≤ ((A.pl P).T.w857491 1 ((A.pl P).T.o.pow κ)).v663963 t := by
  rw [w453328, w453328, ← v747052.Sub.w122697, v747052.Sub.v708928]
  have hc : t * (((P : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) = (((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ)) * t := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hc, ← v747052.Sub.v708928]
  exact v747052.Sub.v146988 _ (v517067.w112036 t le_rfl)

theorem w267974 {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ] {X : T.Sub ι} (hX : T.v229830 X)
    (t : Matrix κ ι ℤ) (hπ : T.w857491 1 (T.o.pow ι) ≤ (T.w857491 1 (T.o.pow κ)).v663963 t) :
    T.v857391 X = T.v857391 (X.map t) + T.v857391 (X ⊓ (T.w857491 1 (T.o.pow κ)).v663963 t) := by
  set w757479 := T.w857491 1 (T.o.pow ι) with w523401
  set w252439 := T.w857491 1 (T.o.pow κ) with w652501
  set W := X ⊓ w252439.v663963 t with hW
  have h1 : X ⊓ w757479 ≤ W := inf_le_inf_left X hπ
  have h2 : W ≤ X := inf_le_left
  have hsum : T.rel X w757479 = T.rel (X.map t) w252439 + T.rel W w757479 := by
    rw [← T.w961613 X w757479, T.rel_add h1 h2, T.w961613 X, T.v817723]
    congr 1
    apply T.v518576
    rw [← inf_assoc, inf_eq_left.2 h2]
  have hfin : T.rel X w757479 ≠ ⊤ := w933686 T hX.2.1
  have ha : T.rel (X.map t) w252439 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_self_add)
  have hb : T.rel W w757479 ≠ ⊤ := ne_top_of_le_ne_top hfin (hsum ▸ le_add_self)
  show (T.rel X w757479).toReal = (T.rel (X.map t) w252439).toReal + (T.rel W w757479).toReal
  rw [hsum, ENNReal.toReal_add ha hb]

theorem w552395 {A : v746865} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.pl P).T.v857391 (A.w199037 P S ⊓ ((A.pl P).T.w857491 1 ((A.pl P).T.o.pow κ)).v663963 t) ≤
      w322504.w553964 (M := (A.res P).M) (A.red P S ⊓ v747052.Sub.v663963 (w837720 (w637941 P) t) ⊥) := by
  set T := (A.pl P).T with hT
  set u' : Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols t (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) with hu'
  set K : A.M.Sub (ι ⊕ κ) := S.w530411 ⊤ ⊓ v747052.Sub.v663963 (w837720 ℚ u') ⊥ with hK
  have hA := w094897 P (w179921 ι κ) K
  have w515719 : A.w199037 P K = (A.w199037 P S).w530411 (T.o.pow κ) ⊓ v747052.Sub.v663963 u' ⊥ := by
    rw [hK, show S.w530411 ⊤ ⊓ v747052.Sub.v663963 (w837720 ℚ u') ⊥ = v746865.v569334 u' (S.w530411 ⊤) from rfl,
      v746865.w178566 P u' _, A.w789482, v746865.w557385]
  have h1 : A.w199037 P S ⊓ (T.w857491 1 (T.o.pow κ)).v663963 t ≤ (A.w199037 P K).map (w179921 ι κ) := by
    letI : Module ℤ T.W := T.mod
    rw [w515719, v747052.Sub.v186788]
    intro x hx
    have w912682 : x ∈ (A.w199037 P S).1 := v747052.Sub.v186788.1 inf_le_left hx
    have hxt : x ∈ ((T.w857491 1 (T.o.pow κ)).v663963 t).1 := v747052.Sub.v186788.1 inf_le_right hx
    rw [v747052.Sub.v205885, w453328, v747052.Sub.v501117] at hxt
    obtain ⟨y, hy, hyx⟩ := hxt
    rw [v747052.Sub.v501117]
    refine ⟨Sum.elim x y, ?_, ?_⟩
    · have hm1 : Sum.elim x y ∈ ((A.w199037 P S).w530411 (T.o.pow κ)).1 := by
        rw [v747052.Sub.w509559]
        exact ⟨w912682, hy⟩
      have w304552 : Sum.elim x y ∈ (v747052.Sub.v663963 u' (⊥ : T.Sub κ)).1 := by
        rw [v747052.Sub.v205885, w015096]
        show v089970 T.W t x + v089970 T.W (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) y ∈ (⊥ : T.Sub κ).1
        rw [w680580, hyx, add_neg_cancel]
        exact Submodule.zero_mem _
      rw [v747052.Sub.v105341]
      exact ⟨hm1, w304552⟩
    · rw [w362020, w120907]
      rfl
  have h2 : (A.red P K).map (w837720 (w637941 P) (w179921 ι κ)) ≤
      A.red P S ⊓ v747052.Sub.v663963 (w837720 (w637941 P) t) ⊥ := by
    have hK' := v746865.w675803 P u' (S.w530411 ⊤) ⊥
    rw [A.w099784, v746865.w771813, v746865.w516836] at hK'
    refine (v747052.Sub.v146988 _ hK').trans ?_
    rw [v747052.Sub.v186788]
    intro x hx
    rw [v747052.Sub.v501117] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have w922698 : z ∈ ((A.red P S).w530411 ⊤).1 := v747052.Sub.v186788.1 inf_le_left hz
    have hz2 : z ∈ (v747052.Sub.v663963 (w837720 (w637941 P) u') ⊥).1 := v747052.Sub.v186788.1 inf_le_right hz
    rw [v747052.Sub.v105341]
    rw [v747052.Sub.w509559] at w922698
    rw [v747052.Sub.v205885, w026193, w015096] at hz2
    have hpr : v089970 (A.res P).M.W (w837720 (w637941 P) (w179921 ι κ)) z = fun i => z (.inl i) := by
      rw [w858472, w120907]
    rw [hpr]
    have h0 : w837720 (w637941 P) (-(((P : ℕ) : ℤ) • (1 : Matrix κ κ ℤ))) = 0 := by
      ext i j
      simp only [w837720, Matrix.map_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul, neg_zero]
    rw [h0, w237600, add_zero] at hz2
    have w304552 : (fun i => z (.inl i)) ∈ (v747052.Sub.v663963 (w837720 (w637941 P) t) (⊥ : (A.res P).M.Sub κ)).1 := by
      rw [v747052.Sub.v205885]
      exact hz2
    exact ⟨w922698.1, w304552⟩
  have hW : T.v857391 (A.w199037 P S ⊓ (T.w857491 1 (T.o.pow κ)).v663963 t) ≤ T.v857391 ((A.w199037 P K).map (w179921 ι κ)) :=
    ENNReal.toReal_mono (w933686 T (v517067.w112036 _ (A.w087250 P K).1.2.1))
      (T.w473026 h1 _)
  exact hW.trans (hA.trans ((w322504.w367611 (M := (A.res P).M)).monotone h2))

theorem w405581 {A : v746865} (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    w322504.w553964 (M := (A.res P).M) ((A.red P S).map (w837720 _ t)) = (A.pl P).T.v857391 ((A.w199037 P S).map t) := by
  apply le_antisymm
  · have hsplit := w322504.w361357 (M := (A.res P).M) (w837720 (w637941 P) t) (A.red P S)
    have hrk := w267974 (A.w087250 P S).1 t (w219514 P t)
    have hk := w552395 P t S
    have hlg : w322504.w553964 (M := (A.res P).M) (A.red P S) = (A.pl P).T.v857391 (A.w199037 P S) := by
      rw [A.w884336, (A.w087250 P S).2]
    linarith
  · exact w094897 P t S

end w883580
