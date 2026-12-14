import P.M37597
import P.M38479
import P.M96689
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : v574918 l}

theorem w129986.w511109 (c : w129986 H i j m ν) (c' : w129986 H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.w628307 ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.w628307, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.v585129.ne'
theorem Std.v477196 (σ : Std H) (c : w129986 H i j m ν) (c' : w129986 H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.v383748 c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.v579514
  obtain ⟨_, _, η, d⟩ := σ.w672810 z
  have := d.two
  rw [e, sub_dotProduct, c.w511109 d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.w511109 d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.v418731 (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := v011509.w546576 (Λ := ⊤) σ
  have nn : ∀ {a}, v010796 H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.w697764 r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.w672810 s.1.v164908
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.w708573 (σ.v383748 d (σ.base.1 t) (by simpa using h2)).1, trivial, v011509.w414510 (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (w313671 (w785338 (H.wt i) ν) η).imp fun _ e => by rw [← e, c.v153280, h]
  exact (σ.w881442 r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem w188182 (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, w333735, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem w013448 {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def v463679 (r : R) (h : w295602 n R) (M : w427199 2 R) : w295602 n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def w287700 (r : R) (h : w295602 n R) : Submonoid (GL (Fin 2) R × w427199 n R) where
  carrier := {a | ∀ M, a.2 *ᵥ v463679 i j r h M = v463679 i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : w427199 n F} (γ : w753623 H F) (δ : w112899 H F) (c : w129986 H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem w753623.w086941 (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have w603763 : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (v011509.w261365 q.ne')).1 p).resolve_right fun f => by rw [f, c.w367541] at q; omega
  have r : w682062 H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.w367541]; omega
  have up : ∀ {u : w427199 n F}, u ∈ w938593 H Λ ⊤ ν → ∃ a, u = x H i a := v011509.w378753 (P := fun u => ∃ a, u = x H i a) ⟨0, (v757584 i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [w603763 p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.w843118 c.v579514 a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, w624511⟩, v, v1, f⟩ := γ.w530282 r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, w886459, -⟩ := γ.w086024 s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (v011509.v345744 e)
  simp only [mulVec_smul, w188182] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.w843118 c.v579514, neg_add_cancel, v757584, one_mul], ← mulVec_mulVec, w188182] at h1
  obtain ⟨z, hz⟩ := v011509.w463425 w886459 i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have w247127 := γ.w739279.w464368 r w624511 fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := w603763 p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = v676901 w _) ▸ p
  obtain ⟨y, -, rfl⟩ := v011509.w468405.1 (δ.tor (A := ⊤) (γ.w484050 s1).1 w886459
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun w247127 _)))) fun _ => trivial)
  exact ⟨_, v011509.w954821 y, _, by rw [f, v011509.w590619, mul_assoc, γ.w843118 c.v579514]⟩
theorem w753623.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : w295602 n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.w086941 δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := v011509.w468405.1 t
  obtain ⟨b, w747348, w583709⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := w294660 (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (w235674 (S := w912200 ν) (i := i) (by simp [w912200, c.two])
    (by simp [w912200, c.two]) (χ a)) (fun p q => by_contra fun f => q (w583709 p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, w124579 _ γ.two, ← mulVec_mulVec, v011509.w150603, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ w747348 h'⟩
omit δ hΛ in
theorem w753623.w072722 : ∃ (r : F) (h : w295602 n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ w287700 i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ w287700 i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = v011509.v157470 u (H.wt i) * A.1 1 1 → (A, v011509.w150603 H u) ∈ w287700 i j r h := by
  obtain ⟨p, hp, up⟩ := γ.v229546 (γ.w255345 c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : w295602 n F)) := fun s => by
    rw [w605519, v011509.w471465 c γ.two hp, v011509.w665387]
  have w087246 := q i
  have w105579 := q j
  have w358612 := w605519 (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have w862949 : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ w617979 H F {0} := w294660 (w911262 (S := {H.wt i}) rfl) (w127874 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.w224517)
  rw [c.two] at w087246
  rw [c.w367541] at w105579
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, w862949 i c.v579514, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [v463679, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, w333735, w087246, w105579, w358612,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have w560602 : v011509.v157470 u (H.wt j) = (v011509.v157470 u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← v011509.w679042, c.w224517, v011509.w378349])
  have w531508 := (v011509.v157470 u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have w142267 := right_ne_zero_of_mul a3
  simp only [v463679, mulVec_add, mulVec_smul, show v011509.w150603 H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [v011509.w150603, mulVec_diagonal, f, v011509.w378349, w862949 a, -mulVec_single, -mulVec_mulVec]]
  simp only [v011509.w150603, v011509.w665387, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, w560602, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : w295602 n F} {A : GL (Fin 2) F}
theorem w706241 (b : (A, g) ∈ w287700 i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [v463679, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem w887069 (w575353 : r ≠ 0) (b : (A, g) ∈ w287700 i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [v463679, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, w575353, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem v253188 (w842588 : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ w287700 i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [v463679, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, w842588, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem w680346 {M : w427199 2 F} {s : F} (e : (M - s • (1 : w427199 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def w173176 : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : w427199 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem w928543 [Finite F] (w733344 : w173176 F) {S : Submonoid (w427199 n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : w295602 n k} {z : k}
    (v0 : v ≠ 0) (w573381 : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, w575353, h0, a1, a2, a3⟩ := γ.w072722 c
  obtain ⟨η, hη⟩ := γ.w739279.v418731 c.v579514
  have w842588 : i ≠ j := fun e => by have := c.w367541; rw [← e, c.two] at this; omega
  have w486683 : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have w222759 : ∀ {A B g g'}, (A, g) ∈ w287700 i j r h → (B, g') ∈ w287700 i j r h → (A * B, g * g') ∈ w287700 i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := v011509.w838960 (P := fun g => ∃ A, (A, g) ∈ w287700 i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(v011509.v157470 u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s w575353]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, w222759 p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ w287700 i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ w287700 i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, w222759 b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => w013448 b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have w560602 := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at w560602
    exact (hS B).2 ⟨_, h2 (v011509.w954821 _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul w560602) (right_ne_zero_of_mul w560602)) ^ η s) B d
      (by rw [v011509.w232163, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul w560602)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (w706241 (w222759 hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, w573381, mulVec_smul, w573381, smul_smul, pow_two]))
  have w731638 : ∀ s : F, (A.1 - s • (1 : w427199 2 F)).det ≠ 0 := fun s e => w486683 (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (w887069 w575353 hA f) v0 w573381
    have t := w680346 e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.v314753).2 (Or.inr rfl)
    have e1 := v011509.w528672 γ.tow161820 c.v314753 (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (w808477 c.v314753 k trivial) (h1 hg)) (w808477 c.v314753 k trivial))
      (w706241 (w222759 (w222759 d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, w573381, mulVec_smul]))
  obtain ⟨B, w747348, -⟩ := a1 1
  obtain ⟨y, y2, w223984⟩ := (hS B).1 ((w733344 S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, w731638⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.w086941 δ c hΛ (h1 y2) (w706241 w223984 (by simp [w747348]))
  obtain ⟨t', t2, -, w823203⟩ := w296321 t1
  have w583709 := mul_mem (h2 t2) y2
  have w277002 : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := w358790 t1
    exact w575353 (v253188 w842588 h0 w223984 w747348 (by rw [e, v757584, mul_one, diagonal_apply_ne _ w842588]))
  rw [← mul_assoc, w823203, one_mul] at w583709
  by_cases a0 : a = 0
  · rw [a0, v757584]; exact one_mem _
  have := mul_mem (mul_mem (h2 (v011509.w821735 η (Units.mk0 _ (div_ne_zero a0 w277002)))) w583709) (h2 (v011509.w821735 (-η) (Units.mk0 _ (div_ne_zero a0 w277002))))
  rwa [w382173, mul_assoc, v011509.w082909, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ w277002] at this

end w581521.w476069
