import P.M99302
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing
variable {Λ : v574918 l} {g g' θ θ' M : w427199 n R} {y z : w295602 n R} {J : Ideal R}

open Classical in
variable (H R Λ) in
def w719490 (b : Fin n) : w427199 n R := diagonal fun a => if H.wt a - H.wt b ∈ Λ then 1 else 0
theorem w601614 : g ∈ w681938 H R Λ ↔ ∀ b, g * w719490 H R Λ b = w719490 H R Λ b * g :=
  ⟨fun h b => Matrix.ext fun p q => by
    rw [w719490, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt p - H.wt q ∈ Λ
    · have e : H.wt p - H.wt b ∈ Λ ↔ H.wt q - H.wt b ∈ Λ := by rw [← sub_add_sub_cancel _ (H.wt q)]; exact add_mem_cancel_left c
      exact (em (H.wt q - H.wt b ∈ Λ)).elim (fun d => by rw [if_pos d, if_pos (e.2 d)]) fun d => by rw [if_neg d, if_neg (mt e.1 d)]
    · rw [h p q c, mul_zero, mul_zero],
  fun h p q (c : _ ∉ Λ) => by
    have := congrFun₂ (h q) p q
    rwa [w719490, mul_diagonal, diagonal_mul, if_neg c, if_pos (by simp), mul_one, zero_mul] at this⟩
theorem w760492 {P : w427199 n R} (e : g * g' = 1) (h : g * P = P * g) : g' * P = P * g' := by
  rw [← mul_one (g' * P), ← e, mul_assoc, ← mul_assoc P, ← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem w691202 (e : g * g' = 1) (h : g ∈ w681938 H R Λ) : g' ∈ w681938 H R Λ := w601614.2 fun b => w760492 e (w601614.1 h b)
theorem w753623.w190290 (γ : w753623 H R) (hm : w954675 H.L θ) (e : θ * θ' = 1) (k : θ ∈ w646443 H R Λ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ w681938 H R Λ :=
  w601614.2 fun b => by
    have e' := mul_eq_one_comm.1 e
    have q : ∀ y ∈ w617979 H R Λ, Commute (ad H.L R y) (θ' * w719490 H R Λ b * θ) := fun y a => by
      rw [Commute, SemiconjBy, mul_assoc _ θ, hm, mul_assoc θ' _ (_ * θ), ← mul_assoc (w719490 H R Λ b), ← w601614.1 (w257354 (k y a)), hm.w819044 e]
      simp only [← mul_assoc, e', one_mul]
    have := v011509.w838960 (P := fun g => Commute g (θ' * w719490 H R Λ b * θ)) (fun u _ => Matrix.ext fun p r => by
      obtain ⟨h, d, hd, h0, -, d2⟩ := γ.v675756
      have := congrFun₂ (q h fun a c => h0 a fun f => c (f ▸ zero_mem Λ)).eq p r
      rw [hd, mul_diagonal, diagonal_mul, mul_comm _ (d r), ← sub_eq_zero, ← sub_mul] at this
      rw [v011509.w150603, mul_diagonal, diagonal_mul, mul_comm]
      exact (em (H.wt p = H.wt r)).elim (fun c => by rw [c]) fun c => by rw [(d2 p r c).mul_right_eq_zero.1 this, zero_mul, zero_mul])
      (fun i _ c a _ => ((Commute.one_left _).add_left ((q _ (w127874 c)).smul_left _)).add_left (((q _ (w127874 c)).pow_left 2).smul_left _))
      (fun _ _ => Commute.mul_left) hg
    rw [← mul_one (_ * w719490 H R Λ b), ← e, mul_assoc θ g, mul_assoc θ, mul_assoc g, mul_assoc θ, ← mul_assoc _ θ θ', mul_assoc g, this.eq]
    simp only [← mul_assoc, e, one_mul]
variable (H Λ J) in
def w832909 : Submodule R (w295602 n R) := w617979 H R Λ ⊓ .pi Set.univ fun _ => J
theorem w281418 (h : ∀ i, y i ∈ J) (a b) : ad H.L R y a b ∈ J := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun i _ => J.mul_mem_right _ (h i)
theorem w729760 (σ : R →+* R) (s : ∀ b ∈ J, σ b ∈ J) (k : θ ∈ w646443 H R Λ) (h : y ∈ w832909 H Λ J) : θ *ᵥ (σ ∘ y) ∈ w832909 H Λ J :=
  ⟨k _ (v525775 σ h.1), fun a _ => show ∑ b, θ a b * σ (y b) ∈ J from J.sum_mem fun b _ => J.mul_mem_left _ (s _ (h.2 b trivial))⟩
section
variable (w513829 : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
include w513829
theorem w476996 {N : w427199 n R} (h : ∀ a b, M a b ∈ J) (h' : ∀ a b, N a b ∈ J) : M * N = 0 :=
  Matrix.ext fun _ _ => Matrix.mul_apply.trans (Finset.sum_eq_zero fun _ _ => w513829 _ (h _ _) _ (h' _ _))
theorem w230487 (h : y ∈ w832909 H Λ J) (h' : z ∈ w832909 H Λ J) : (1 + ad H.L R y) * (1 + ad H.L R z) = 1 + ad H.L R (y + z) := by
  rw [mul_add, mul_one, add_mul, one_mul, w476996 w513829 (w281418 fun i => h.2 i trivial) (w281418 fun i => h'.2 i trivial), add_zero, w512220, add_assoc]
theorem w338122 (h : ∀ a b, M a b ∈ J) (y) : (1 + M) * ad H.L R y = ad H.L R ((1 + M) *ᵥ y) * (1 + M) ↔
    ad H.L R (M *ᵥ y) = M * ad H.L R y - ad H.L R y * M := by
  rw [add_mulVec, one_mulVec, w512220, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
    w476996 w513829 (w281418 (y := M *ᵥ y) fun i => show ∑ b, M i b * y b ∈ J from J.sum_mem fun b _ => J.mul_mem_right _ (h i b)) h, add_zero, add_assoc, add_right_inj, eq_sub_iff_add_eq', eq_comm]
theorem w753623.w321633 (γ : w753623 H R) (hg : g ∈ w624951 H R Λ.toAddSubmonoid) (h : w095252 J g 1) : ∃ y ∈ w832909 H Λ J, g = 1 + ad H.L R y := by
  obtain ⟨y, e⟩ := γ.v668078 fun i => (w338122 w513829 h _).1 (by rw [add_sub_cancel]; exact hg.1 _)
  refine ⟨y, ⟨fun _ => γ.v928440 (e ▸ sub_mem hg.2 (w310763 (zero_mem Λ) _)), fun i _ => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun
    ((γ.map (Ideal.Quotient.mk J)).inj (y := Ideal.Quotient.mk J ∘ y) ?_) i)⟩, by rw [← e, add_sub_cancel]⟩
  rw [← w600122, ← e]; exact Matrix.ext fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
theorem w753623.w593209 (γ : w753623 H R) (δ : w112899 H R) (h : y ∈ w832909 H Λ J) : 1 + ad H.L R y ∈ G H Λ ⊤ := by
  have := isLocalHom_of_le_jacobson_bot J fun a b => Ideal.mem_jacobson_bot.2 fun c =>
    IsUnit.of_mul_eq_one (1 - a * c) (by linear_combination (-c * c) * w513829 a b a b)
  have e := w230487 w513829 h (neg_mem h)
  rw [add_neg_cancel, w611040, add_zero] at e
  have s := add_mem (w310763 (zero_mem Λ) _ : (1 : w427199 n R) ∈ w681938 H R Λ) (w257354 h.1)
  refine γ.lift δ _ (Ideal.Quotient.mk_surjective (I := J)) (fun v => (w338122 w513829 (w281418 fun i => h.2 i trivial) v).2 (w343292 _ _)) e s (w691202 e s) ?_
  rw [map_add, map_one, show (Ideal.Quotient.mk J).mapMatrix _ = 0 from Matrix.ext fun a b =>
    Ideal.Quotient.eq_zero_iff_mem.2 (w281418 (fun i => h.2 i trivial) a b), add_zero]
  exact one_mem _
end
theorem w862089 : w095252 J g g' ↔ (Ideal.Quotient.mk J).mapMatrix g = (Ideal.Quotient.mk J).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (congrFun₂ h a b)⟩
variable (γ : w753623 H R) (δ : w112899 H R) (I : Ideal R) [IsAdicComplete I R]
include γ δ
theorem w753623.v054060 {p : ℕ → w427199 n R → Prop} (st : ∀ j, ∀ h ∈ G H Λ ⊤, p j h → ∃ h' ∈ G H Λ ⊤, p (j + 1) h' ∧ w095252 (I ^ (j + 1)) h h')
    (hg : g ∈ G H Λ ⊤) (h0 : p 0 g) : ∃ h ∈ G H Λ ⊤, w095252 I g h ∧ ∀ j, ∃ h', p j h' ∧ w095252 (I ^ j) h' h := by
  choose! s s1 s2 w624511 using st
  let f : ℕ → w427199 n R := fun j => j.rec g s
  have f1 : ∀ j, f j ∈ G H Λ ⊤ ∧ p j (f j) := fun j => j.rec ⟨hg, h0⟩ fun j a => ⟨s1 j _ a.1 a.2, s2 j _ a.1 a.2⟩
  have f2 := fun j => w624511 j _ (f1 j).1 (f1 j).2
  choose h hh using fun a b => IsPrecomplete.prec' (I := I) (fun j => f j a b) ((AdicCompletion.isAdicCauchy_iff I R _).2 fun j =>
    SModEq.sub_mem.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right j.le_succ (f2 j a b)))
  have w207706 : ∀ j, w095252 (I ^ j) (f j) (of h) := fun j a b => by simpa [SModEq.sub_mem] using hh a b j
  have w816711 : ∀ j, (Ideal.Quotient.mk (I ^ j)).mapMatrix (of h) ∈ G H Λ ⊤ := fun j => w862089.1 (w207706 j) ▸ w558780 _ γ.two (f1 j).1
  have z : ∀ a : R, (∀ j, Ideal.Quotient.mk (I ^ j) a = 0) → a = 0 := fun a e => IsHausdorff.haus' (I := I) a fun j =>
    SModEq.zero.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem.1 (e j))
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  obtain ⟨h', e⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit (Ideal.Quotient.mk (I ^ 1)) (of h).det (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 ((γ.map (Ideal.Quotient.mk _)).w667625 (w816711 1)).1))).exists_right_inv
  have sh : of h ∈ w681938 H R Λ := fun a b c => z _ fun j => ((γ.map (Ideal.Quotient.mk _)).w484050 (w816711 j)).2 a b c
  refine ⟨of h, γ.lift δ _ Ideal.Quotient.mk_surjective (w033987 fun i => sub_eq_zero.1 (Matrix.ext fun a b => z _ fun j => congrFun₂
    ((w071569 (Ideal.Quotient.mk (I ^ j)) _ i).trans (sub_eq_zero.2 (((γ.map (Ideal.Quotient.mk _)).w484050 (w816711 j)).1 _))) a b)) e sh (w691202 e sh) (w816711 1),
    pow_one I ▸ w862089.2 ((w862089.1 (f2 0)).trans (w862089.1 (w207706 1))), fun j => ⟨_, (f1 j).2, w207706 j⟩⟩
theorem w753623.w754315 (σ : R →+* R) (hσ : ∀ a ∈ I, σ a ∈ I) (hm : w954675 H.L θ) (e : θ * θ' = 1) (k : θ ∈ w646443 H R Λ) (hg : g * θ' ∈ G H Λ ⊤)
    (w333840 : ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A) (τ : A →+* A), Function.Surjective (algebraMap R A) →
      τ.comp (algebraMap R A) = (algebraMap R A).comp σ → (∀ a ∈ I, ∀ b ∈ J, a • b = 0) → (∀ a ∈ J, ∀ b ∈ J, a * b = 0) → (∀ b ∈ J, τ b ∈ J) →
      ∀ y ∈ w832909 H Λ J, ∀ h h' : w427199 n A, h * h' = 1 → h * (algebraMap R A).mapMatrix g * τ.mapMatrix h' = (1 + ad H.L A y) * (algebraMap R A).mapMatrix θ →
        ∃ z ∈ w832909 H Λ J, z + y = (algebraMap R A).mapMatrix θ *ᵥ (τ ∘ z))
    {h₀} (h0 : h₀ ∈ G H Λ ⊤) (h1 : w095252 I (h₀ * g) (θ * σ.mapMatrix h₀)) : ∃ h ∈ G H Λ ⊤, w095252 I h₀ h ∧ h * g = θ * σ.mapMatrix h := by
  have e' := mul_eq_one_comm.1 e
  have sp : ∀ j, I ^ j ≤ (I ^ j).comap σ := fun j => (Ideal.pow_right_mono (show I ≤ I.comap σ from hσ) j).trans (Ideal.le_comap_pow σ j)
  obtain ⟨h, a, b, c⟩ := γ.v054060 δ I (p := fun j h => w095252 (I ^ (j + 1)) (h * g) (θ * σ.mapMatrix h)) (fun j h a b => by
    let π := Ideal.Quotient.mk (I ^ (j + 2))
    have sj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let τ := Ideal.quotientMap _ σ (sp (j + 2))
    have t : τ.comp π = π.comp σ := Ideal.quotientMap_comp_mk _
    have m : ∀ a, π a ∈ (I ^ (j + 1)).map π ↔ a ∈ I ^ (j + 1) := fun a => Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (by omega))
    have z : ∀ a ∈ I, ∀ b ∈ (I ^ (j + 1)).map π, π a * b = 0 := fun a p => sj.forall.2 fun b q =>
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_succ' I (j + 1) ▸ Ideal.mul_mem_mul p ((m b).1 q))
    have z' : ∀ a ∈ (I ^ (j + 1)).map π, ∀ b ∈ (I ^ (j + 1)).map π, a * b = 0 := sj.forall.2 fun a p => z a (Ideal.pow_le_self (by omega) ((m a).1 p))
    obtain ⟨h', a1, a2, a3⟩ := γ.w086024 a
    have w560602 := w558780 σ γ.two a1
    obtain ⟨y, w223984, y2⟩ := (γ.map π).w321633 z' (g := π.mapMatrix (h * (g * θ') * (θ * σ.mapMatrix h' * θ'))) (Λ := Λ)
      ⟨w791900 π ((γ.w484050 (mul_mem a hg)).1.mul ((hm.mul (γ.w484050 w560602).1).mul (hm.v308409 e))),
        w401351 π (w680974 (γ.w484050 (mul_mem a hg)).2 (γ.w190290 hm e k w560602) (v011509.v674825 Λ))⟩ fun p q => by
      rw [← map_one π.mapMatrix, ← map_sub]
      refine (m _).2 (w862089.2 ?_ p q)
      rw [← mul_assoc h, mul_assoc, mul_assoc θ, ← mul_assoc θ', e', one_mul, map_mul, w862089.1 b, ← map_mul,
        v011509.w962140 e (by rw [← map_mul, a2, map_one])]
    replace y2 : π.mapMatrix h * π.mapMatrix g * τ.mapMatrix (π.mapMatrix h') = (1 + ad H.L _ y) * π.mapMatrix θ := by
      rw [← y2, v817012, t, ← v817012, ← map_mul, ← map_mul, ← map_mul]
      simp only [mul_assoc, ← mul_assoc θ' θ, e', one_mul, mul_one]
    obtain ⟨v, v1, v2⟩ := w333840 _ _ τ sj t z z' (sj.forall.2 fun b q => (m _).2 (sp _ ((m b).1 q))) y w223984 _ _ (by rw [← map_mul, a2, map_one]) y2
    have := isLocalHom_of_le_jacobson_bot (I ^ (j + 2)) ((Ideal.pow_le_self (by omega)).trans (IsAdicComplete.le_jacobson_bot I))
    obtain ⟨r, r1, r2⟩ := w036939 π γ.two sj ((γ.map π).w593209 z' (δ.map π) v1)
    refine ⟨_, mul_mem r1 a, w862089.2 (show π.mapMatrix _ = π.mapMatrix _ from ?_), w862089.2 ?_⟩
    · rw [map_mul _ θ, v817012, ← t, ← v817012, ← mul_one (π.mapMatrix (r * h * g)), ← map_one (τ.comp π).mapMatrix, ← a3, ← v817012]
      simp only [map_mul, r2, ← mul_assoc]
      rw [mul_assoc (1 + _), mul_assoc (1 + _), y2, ← mul_assoc, w230487 z' v1 w223984, v2, map_add, map_one, w600122, mul_add, add_mul, w791900 π hm,
        one_mul, mul_one]
      rfl
    · rw [map_mul, w862089.1 (show w095252 _ r 1 from fun p q => (m _).1 ?_), map_one, one_mul]
      exact Set.mem_of_eq_of_mem (congrFun₂ (show π.mapMatrix (r - 1) = _ by rw [map_sub, r2, map_one, add_sub_cancel_left]) p q)
        (w281418 (fun i => v1.2 i trivial) p q)) h0 ((pow_one I).symm ▸ h1)
  refine ⟨h, a, b, sub_eq_zero.1 (Matrix.ext fun p q => IsHausdorff.haus' (I := I) _ fun j => SModEq.zero.2 ?_)⟩
  obtain ⟨h', c1, c2⟩ := c j
  rw [smul_eq_mul, Ideal.mul_top]
  refine w862089.2 ?_ p q
  rw [map_mul, map_mul, ← w862089.1 c2, ← w862089.1 (show w095252 _ (σ.mapMatrix h') (σ.mapMatrix h) from fun p q => Set.mem_of_eq_of_mem (map_sub σ _ _).symm (Ideal.mem_comap.1 (sp j (c2 p q)))),
    ← map_mul, ← map_mul]
  exact w862089.1 fun p q => Ideal.pow_le_pow_right j.le_succ (c1 p q)
omit γ δ

def v558972 (τ : R →+* R) (g : w427199 n R) : ℕ → w427199 n R
  | 0 => 1
  | m + 1 => g * τ.mapMatrix (v558972 τ g m)
theorem w873033 (τ : R →+* R) (g : w427199 n R) (m) : v558972 τ g m = ((List.range m).map fun j => g.map (τ ^ j : R →+* R)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [v558972, ih, map_list_prod, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    exact congrArg (fun f => g * ((List.range m).map f).prod) (funext fun j => by simp only [Function.comp, Nat.succ_eq_add_one, pow_succ']; rfl)
theorem w219274 {A : Type} [CommRing A] {φ : R →+* A} {σ τ} (e : RingHom.comp τ φ = φ.comp σ) (g : w427199 n R) (m) :
    φ.mapMatrix (v558972 σ g m) = v558972 τ (φ.mapMatrix g) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih => rw [v558972, v558972, map_mul, v817012, ← e, ← v817012, ih]
theorem w063958 (τ : R →+* R) (e : θ * θ' = 1) (m) : v558972 τ (θ * g * τ.mapMatrix θ') m = θ * v558972 τ g m * (τ ^ m).mapMatrix θ' := by
  induction m with
  | zero => exact (((congrArg₂ _ (mul_one θ) rfl)).trans e).symm
  | succ m ih =>
    rw [v558972, v558972, ih, mul_assoc _ (τ.mapMatrix θ'), ← map_mul, ← mul_assoc θ', ← mul_assoc θ', mul_eq_one_comm.1 e, one_mul, map_mul, pow_succ', ← mul_assoc,
      mul_assoc θ]
    rfl
theorem w792563 (reg : w672629) : w193571 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := w735034 reg σ
  obtain ⟨c2, -, h2⟩ := σ.w858857
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ τ e ζ ok w012213 pr w617143 t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', w510753⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have w823203 : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ w012213.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← w873033] at hn
  obtain ⟨h, a1, _, a2, u, a3, w560602, w531508⟩ := γ'.w089991 δ' (w510753 Λ) (w558780 _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := v011509.w468405.1 a2
  obtain ⟨-, w747348, w583709⟩ := γ'.w257265 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, v558972 (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [v558972, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow w531508, ← (γ'.w667625 a1).1.mul_left_inj, ← (SemiconjBy.pow_right w560602 e).eq, ← q, ← w219274 w823203, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (w445020 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.w171840.1 a3).2 fun j ih => by
    have := w502688 (w159407 (v011509.v674825 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.w171840.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, w583709, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [v011509.w150603, diagonal_pow, f, v011509.w408466] using congrFun₂ w747348 b b)
  replace a1 := w036939 _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have w020316 : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← w823203, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, w617143]; simp)))))
  obtain ⟨d, d1, d2, d3, w485701⟩ : ∃ d, d = H.w857491 (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, w202949 (v011509.w821735 _ _), by rw [w956639, w020316], by rw [w943659, w617143, w880083]⟩
  obtain ⟨d', w531433, w644158, -⟩ := γ.w086024 d2
  obtain ⟨k, w456038, -, w475049⟩ := γ.w754315 δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.w484050 d2).1 w644158
    (fun _ a => w294660 (γ.w484050 d2).2 a (v011509.v674825 Λ)) (mul_mem hg w531433) (fun A _ _ J ρ sj r1 _ w080042 w773159 y w223984 p p' p1 p2 => by
      have w587179 := γ.map (algebraMap O A)
      have s2 := w558780 (algebraMap O A) γ.two d2
      have w624511 := congrArg (algebraMap O A).mapMatrix d3
      have w886459 := congrArg (algebraMap O A).mapMatrix w485701
      have w407511 := w063958 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← w219274 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at w407511
      rw [v817012, ← r1, ← v817012] at w624511
      rw [map_pow, map_one] at w886459
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → w295602 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ w832909 H Λ J ∧ v558972 ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [v558972, S, w611040]⟩ fun m ih =>
          have a := w729760 ρ w773159 (fun _ a => w294660 (w587179.w484050 s2).2 a (v011509.v674825 Λ)) ih.1
          ⟨add_mem w223984 a, by
            rw [v558972, ih.2, map_mul, map_pow, w624511, map_add, map_one, w600122, mul_assoc, ← mul_assoc D, mul_add, (w587179.w484050 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, w230487 w080042 w223984 a, mul_assoc, pow_succ']⟩
      have w649985 : S e = 0 := w587179.inj (add_eq_left.1 (((S1 e).2.trans (by rw [w886459, mul_one])).symm.trans (w407511.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ w012213.map (algebraMap O A)).exists_left_inv
      have w831177 := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [w649985, show S 0 = 0 from rfl, add_zero, add_zero] at w831177
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, w831177]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (w862089.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, w560602, mul_one, v817012, ← w823203, d1, w956639, v011509.w495937]
        exact congrArg (v011509.w150603 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, w456038, _, d1 ▸ w475049⟩

end w581521.w476069
