import P.M23320
import P.M27053
import P.M63649

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w769078
open Matrix w810138 v747052
open W (w039537 w093127 w997872 w409063 Pair w921278)
open w926680 (w576462 w806956 w770535 w300119 w775528 v153280 w367322 v405171 w277309)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : w427199 m R} {B B' : v460876 g' R} {S T : Matrix (w613553 g) (Fin m ⊕ w613553 g') R}
  {S' T' : Matrix (Fin m ⊕ w613553 g') (w613553 g) R}
variable (S S') in
def w456816 : w427199 m R × v460876 g' R →ₗ[R] v460876 g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem w416130 : w456816 S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem w857362 (f : R →+* R') : (w456816 S S' (A, B)).map f = w456816 (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [w416130, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev w664428 : Prop := w387038 (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : w664428 ψ e S S') (F' : w664428 ψ e₂ T T')
include F
theorem w664428.map (f : R →+* R') : w664428 (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using w387038.map F f
theorem w668482 : w456816 T S' (A, B) * w456816 S T' (A', B') = w456816 T T' (A * e * A', B * B') := by
  simp [w416130, F.mul, fromBlocks_multiply]
theorem w169632 : (w456816 S S' (A, B)).trace = (A * e).trace + B.trace := by simp [w416130, F.v159054, fromBlocks_multiply, w188015]
theorem w408825 (a : w325014 ψ A (-A)) (b : w238469 B) : w238469 (w456816 S S' (A, B)) :=
  w681043.1 ((F.v179057 F (a.w283160 (w681043.2 b))).trans (congrArg _ (map_neg (w456816 S S') (A, B))))
theorem w677304 : w456816 S S' (A, B) = w456816 S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem w203393 {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : w063846} {ρ : Fin D.n → w427199 m ℚ} {ψ a e' e₂ : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {x x' y : w295602 D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : w427199 D.n ℚ} {S T : Matrix (w613553 g) (Fin m ⊕ w613553 g') ℚ}
  {S' T' : Matrix (Fin m ⊕ w613553 g') (w613553 g) ℚ} {σ σ' : w300491 g'}
variable (ρ z S S' σ) in
def v833724 (x : w295602 D.n ℝ) : w300491 g := Classical.epsilon fun τ => τ ∈ w499241 g ∧ w040329 τ = w456816 (v054026 S) (v054026 S') (w269734 ρ z x, w040329 σ)
theorem w065621 (d : w806956 Y S) (d' : w806956 Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ w613553 g') (Fin m ⊕ w613553 g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : v460876 g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := w204939.1 d
  obtain ⟨k', a', b', h'⟩ := w204939.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : w765278 ρ ψ a z y t e X q) (V : v080436 ρ ψ a e' z e y q i l) (F : w664428 ψ e' S S') (hσ : σ ∈ w499241 g')
include R V F hσ
theorem w493175 (hx : x ∈ w409063 D (w093127 l)) : v833724 ρ z S S' σ x ∈ w499241 g ∧ w040329 (v833724 ρ z S S' σ x) = w456816 (v054026 S) (v054026 S') (w269734 ρ z x, w040329 σ) := by
  have G : w664428 (w093127 ψ) (w093127 e') (v054026 S) (v054026 S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨w747348, -, w583709, -⟩ := (w550940 g').1 σ hσ
  refine Classical.epsilon_spec (w174642.w787126.w288256 ?_ ?_)
  · rw [w668482 G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, w747348]
    exact (map_neg (w456816 _ _) (w093127 e', 1)).trans (by rw [w416130, G.v153197, G.i])
  have := (w203393 (w603763 R hx.1) w583709).conjTranspose_mul_mul_same (B := v054026 S') fun u v c => by
    simpa [G.i] using congrArg (v054026 S *ᵥ ·) c
  rwa [w416130, ← G.q, show fromBlocks (w093127 ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (w269734 ρ z x) 0 0 (w040329 σ) * fromBlocks (w093127 e') 0 0 1 =
    fromBlocks (w093127 ψ * w961203 ρ z x) 0 0 (w814766 σ) * fromBlocks (w093127 e') 0 0 1 by simp [fromBlocks_multiply, a3, w814766], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem w321856 (o : D.v463352 D l ∧ l * l = 1 ∧ w921278 Y l) (d : w806956 Y S) (d' : w806956 Y S') (w497214 : X ≤ Y) {Z₁ : Set (v460876 g' ℤ)}
    (s : w040329 σ ∈ Submodule.span ℝ (w163463 '' Z₁)) (s' : ∀ A ∈ Z₁, w576462 A ≤ Y ∧ w238469 A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : w775528 D l (fun k => w456816 S S' (ρ k, 0)) (v833724 ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : w664428 (w093127 ψ) (w093127 e') (v054026 S) (v054026 S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, v153280 D (fun k => w456816 S S' (ρ k, 0)) v = w456816 (v054026 S) (v054026 S') (v647467 ρ v, 0) := fun v => by
    rw [v647467, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((w857362 (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have w221971 : w093127 e' * w093127 e' = w093127 e' := (w083786 _ _).symm.trans (congrArg w093127 V.id.1)
  have r2 : ∀ v, w039537 l v = v → (v153280 D (fun k => w456816 S S' (ρ k, 0)) v ^ 2).trace = (v647467 ρ v ^ 2 * w093127 e').trace := fun v f => by
    rw [r, sq, w668482 G, w169632 G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.w067924 v f).eq, ← mul_assoc (w093127 e'), w221971,
      ← (V.w067924 v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have w747348 : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace w747348 := And.intro (w747348.1.trans hB) (And.intro (w747348.2.1.trans hB) (w747348.2.2.trans hB))
  obtain ⟨N, n0, n1, w570428, -⟩ := w065621 d d'
  have w276667 : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := w204939.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact w617143
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (v460876 g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, w325014 ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    w684624 A = (N : ℚ) • w456816 S S' (b, w684624 c)}
  have re : ∀ {A b c}, w684624 A = (N : ℚ) • w456816 S S' (b, w684624 c) → w163463 A = (N : ℝ) • w456816 (v054026 S) (v054026 S') (w093127 b, w163463 c) := fun {A b c} w => by
    have u : ∀ {g} (A : v460876 g ℤ), w163463 A = v054026 (w684624 A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • v054026 _).trans (congrArg₂ _ (Rat.cast_natCast N) (w857362 _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → w325014 ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      w456816 (v054026 S) (v054026 S') (w093127 b, w163463 c) ∈ Submodule.span ℝ (w163463 '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (w570428 _ (w.w283160 (w476996 c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, w576462 c ≤ Y ∧ w238469 (w684624 c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [w576462, w238469]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [w238469, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, w522308 o.2.2 w747348.2.1, fun j => w522308 (w130238 (w130238 d (w046473 (w522308 (R.den.1 j) w497214) fun _ _ => zero_mem _)) d')
    w747348.1, R.w033404.1⟩, fun v v' f f' => ⟨r v ▸ w408825 G (w545319 p v) (by simp [w238469]), ?_⟩, ⟨w456816 (v054026 S) (v054026 S') (z, w040329 σ), U, ?_, ?_,
      fun x hx => ⟨(w493175 R V F hσ hx).1, by rw [(w493175 R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [w269734]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, w668482 G, w668482 G, ← map_sub, Prod.mk_sub_mk, sub_self, w677304 G, w159196 p, (V.w067924 v f).eq, (V.w067924 v' f').eq,
      mul_assoc _ (v647467 ρ v), mul_assoc _ (v647467 ρ v'), ← mul_sub, ← mul_assoc, w221971]
  · rw [← Prod.fst_add_snd (z, w040329 σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (w456816 (v054026 S) (v054026 S') ∘ₗ .inl ℝ _ _) (.span ℝ (w163463 '' U)))).2 ?_ (v280951 R))
      ((Submodule.span_le (p := .comap (w456816 (v054026 S) (v054026 S') ∘ₗ .inr ℝ _ _) (.span ℝ (w163463 '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (w276667 j)
        (v.neg_pow a ▸ (w681043.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ w073506 R V u)
      rwa [w364151, map_pow, show w163463 (0 : v460876 g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [w325014]) (by simp; positivity)
      rwa [w364151, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := w542506 V.id.2.2.1.symm u
    have sp := w408825 F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, w143237 ?_, ?_, fun v f => ?_⟩
    · have w : (-w684624 c * w684624 c).trace ≤ Y := by
        rw [← w659925 (w681043.2 (s0 c v).2.1), w141898, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← w141898, show A.map _ = _ from h, w193721, w659925 (w681043.2 sp), ← map_neg, Prod.neg_mk,
        w668482 F, w169632 F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans w747348.2.2
    · rw [w684624, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, w684624, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine w143237 (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, w668482 F, w668482 F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← w542506 V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        w542506 (w542506 rfl u).symm u']
    have : Commute (w093127 b) (v647467 ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (w542506 (p.lie k k).2.2.symm u).symm w735801) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, w668482 G, w668482 G, mul_zero, zero_mul, (V.w067924 v f).eq, ← w083786, ← be, w083786,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (v647467 ρ v) (v647467 ρ x) := (sub_eq_zero.1 ((w159196 p x v).symm.trans (by rw [u, w698773, map_zero]))).symm
  have := v804236 (w603763 R hx.1) (w603763 R hx.1) (w175835 p (w220290 p v) c).eq (w545319 p v) w221971 V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := w058865 R hx.1 v
  rw [L.w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w497214.trans w747348.2.1)) (w708367.w842308 hx.1 v))
theorem w563042 (V' : v080436 ρ ψ a e₂ z e y q i' l') (F' : w664428 ψ e₂ T T') (hσ' : σ' ∈ w499241 g') (hx : x ∈ w409063 D (w093127 l)) (hx' : x' ∈ w409063 D (w093127 l'))
    (d : w806956 Y T) (d' : w806956 Y S') {φ φ' φ''} (b : w806956 Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : v054026 φ * fromBlocks (w269734 ρ z x) 0 0 (w040329 σ) = fromBlocks (w269734 ρ z x') 0 0 (w040329 σ') * v054026 φ)
    (j : w325014 (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    w367322 B₁ (v833724 ρ z S S' σ x) (v833724 ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.v153197, F.i])).ne_zero,
    w522308 (w130238 (w130238 d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.w576462 F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(w493175 R V F hσ hx).2, (w493175 R V' F' hσ' hx').2, w416130, w416130, show toR (T * φ * S') = v054026 T * v054026 φ * v054026 S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (w387038.map F _).mul, (w387038.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (v054026 φ), ← Matrix.map_mul, u]

end w581521.w569026.w769078
