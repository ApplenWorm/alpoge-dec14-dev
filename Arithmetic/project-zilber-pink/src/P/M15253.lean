import P.M89191
import P.M29533
import P.M45754
import P.M77392
import P.M02019
import P.M01167

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.w909238.w813371
open w581521 MvPolynomial K U.v129527

theorem w774219 : w431694 := fun n L J _ J' m M R r θ ζ a => by
  have h := w126603 L m
  have h2 := w082110 L m
  obtain ⟨θ', p, q⟩ : ∃ θ', w333690 L (v202846 L J') (w293545 L J') (w499190 L J') θ' M R ζ ∧
      w500268 L (v202846 L J') (w293545 L J') θ' = w500268 L (v202846 L J) (w293545 L J) θ := by
    rw [h, h2, w085445 h]
    exact ⟨θ, (w482485 L).1 a, rfl⟩
  refine ⟨θ', (w482485 L).2 p, fun c k b => ?_⟩
  unfold v475981 w133511 w651722 at b ⊢
  rwa [show v439092 L J' θ' = v439092 L J θ from q, h, w085445 h, w773417 h h2, w450013 h h2, w475269 h h2,
    w676123 h, w869173 h] at b

theorem w029398 {D : w063846} {M w j : ℕ} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} (h : ∀ i, D.w387038 M w (θ · i)) {P : MvPolynomial κ ℂ}
    (p : P.IsHomogeneous j) : D.w387038 M (w * j) fun y => eval (θ y) P := ⟨v568754.w271985 (fun i => (h i).1) P, fun γ g y u => by
  have e : θ (v089970 γ y) = D.w825404 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ w • θ y := funext fun i => (h i).2 γ g y u
  simp only [e, w228282.w145791 p, pow_mul]⟩
theorem w495459 {B κ μ : Type} {Y : Set B} {θ : B → κ → ℂ} {Θ : B → μ → ℂ} {p : B → μ × μ → ℂ} {l : ℕ} (h : v601406 Y θ Θ)
    (e : ∀ y ∈ Y, ∀ m, p y m = Θ y m.1 * Θ y m.2 ^ l) : v601406 Y θ p := fun x u => by
  obtain ⟨o, t, d, P, a, b, c⟩ := h x u
  obtain ⟨j, o⟩ := Function.ne_iff.1 o
  have k : ∀ y ∈ Y, ∀ i, eval (p y) (rename (·, j) (P i)) = (Θ y j ^ l) ^ d * eval (Θ y) (P i) := fun y v i => by
    rw [eval_rename, ← w228282.w145791 (a i)]
    exact congrArg (eval · _) (funext fun s => (e y v _).trans (mul_comm _ _))
  refine ⟨Function.ne_iff.2 ⟨(j, j), (e x u _).trans_ne (mul_ne_zero o (pow_ne_zero _ o))⟩, t, d, fun i => rename (·, j) (P i),
    fun i => (a i).rename_isHomogeneous, (k x u t).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ o)) b), fun y v =>
      ⟨fun i => ?_, fun n => (c y v).2 (right_ne_zero_of_mul ((k y v t).symm.trans_ne n))⟩⟩
  rw [k y v, k y v, mul_left_comm, (c y v).1 i, mul_left_comm]
variable {R r l : ℕ} {ζ : ℂ}
theorem w365974 {σ : Type} {P : MvPolynomial σ ℤ} (B : w524132 R) (h : w117227 R P) : v071449 R (map (algebraMap ℤ ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ _)).trans h.1, fun m => coeff_map (algebraMap ℤ ℂ) P m ▸ w060607.w511838 (h.2 m) (le_trans (by omega) B)⟩
theorem w313822 (B : w524132 R) {P : MvPolynomial Unit ℤ} (o : P ≠ 0) (h : w117227 R P) (e : aeval (fun _ => ζ) P = 0) : w123946 (A 2 R) ζ := by
  have := v921748.w130823 (s := w407511 B) (w365974 B h) (Unit × ℂ) (fun a _ => a.2) _
  refine v783589.w761550.1 Unit ℂ _ (w693945.w641148 (j := 1) B) (w294069 B _) (w294069 B _) () ζ (·.elim)
    (w272860 (K.P.mono this.h (w102175 B _ (by decide))) ((eval_map _ _ _).trans e) (not_forall.1 fun k => o ?_)) ()
  exact map_injective (algebraMap ℤ ℂ) Int.cast_injective ((MvPolynomial.funext fun x => (k (x ())).trans (map_zero _).symm).trans (map_zero _).symm)
theorem w685942 (B : w524132 R) (c : r ≤ R) (c' : l ≤ R) (z : w123946 R ζ) {𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ)} (h : ∀ P ∈ 𝓔 ∪ 𝓧, w117227 R P) :
    w671894 (A 1 R) fun u : Fin r × Fin r → ℂ => ∃ (v : Option (Fin r) → ℂ) (s : ℂ), v none = ζ ∧
      ((∀ P : 𝓔, eval v (map (algebraMap ℤ ℂ) P.1) = 0) ∧ ∃ P : 𝓧, eval v (map (algebraMap ℤ ℂ) P.1) ≠ 0) ∧
        s ≠ 0 ∧ ∀ m, u m = s * (v (some m.1) * v (some m.2) ^ l) := by
  have : w219439 (w407511 B) r 0 := ⟨c⟩
  have : w219439 (w407511 B) l 0 := ⟨c'⟩
  have : K.w779472 ℂ (w407511 B) ζ 1 := .v376620 z
  have := fun P : 𝓔 => v921748.w130823 (s := w407511 B) (w365974 B (h P.1 (.inl P.2)))
  have := fun P : 𝓧 => v921748.w130823 (s := w407511 B) (w365974 B (h P.1 (.inr P.2)))
  exact w078961 B

theorem v308409 (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (ch : v568754.w832119) (nu : v568754.w181703) (w603763 : v568754.w812411) : w763814 := by
  rintro D M k₀ n θ r θ' R ζ M0 - ⟨⟨𝒯, b, one⟩, w450000, w357546, -, full⟩ B w049053 w457948
  classical
  have le : D.w499190 M ≤ D.w499190 1 := fun _ u => v568754.w648609 lv (v568754.v905798 lv u)
  obtain ⟨d, d0, w287158, up, w807418⟩ := v568754.w558391.w622782 lv fr ho le
  obtain ⟨k, w456038, w230848, f1, f2⟩ := w457948.form
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 w450000
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 w456038
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : w295602 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have w257789 : ∀ i, D.w387038 M (k + 1) (Θ · i) := fun i => ⟨(w603763 D _ le).1 ⟨_, p1 i⟩, (p1 i).2.1⟩
  have w207706 : ∀ y F, w012146 D.L D.y₀ y F → Θ y = d F ^ (k + 1) • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have w579066 := fun y F h => pow_ne_zero (k + 1) (d0 y F h)
  have cn : ∀ W ⊆ D.X, v439092 D.L D.y₀ θ' W = w915899 W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (w579066 y F h), by rw [w207706 y F h, smul_smul, div_mul_cancel₀ _ (w579066 y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (w287158 y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w579066 y F h), by rw [e, w207706 y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ v439092 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose a a1 a2 using fun m : Fin r × Fin r => full (k + 1) _ (mul_comm (k + 1) (l + 1) ▸
    w029398 w257789 (add_comm 1 l ▸ (isHomogeneous_X ℂ m.1).mul (isHomogeneous_X_pow m.2 l)))
  have a3 : ∀ y ∈ D.X, ∀ m, v644959 a (θ y) m = Θ y m.1 * Θ y m.2 ^ l := fun y u m => (a2 m y u).symm.trans (by simp)
  have w136914 : v601406 D.X θ Θ := fun x u => by
    obtain ⟨T, v, o⟩ := b.model.w344779 x u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T v)
    rw [Finset.prod_singleton] at o
    have : ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ), P.IsHomogeneous (e + 2 * (l + 1)) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
        ∀ y ∈ D.X, θ y t * (θ y i * θ y t ^ (2 * k)) * eval (Θ y) Q = eval (Θ y) P := fun i => by
      have g := w029398 w357546 ((isHomogeneous_X ℂ t).mul ((isHomogeneous_X ℂ i).mul (isHomogeneous_X_pow t (2 * k))))
      rw [show (l + 1) * (1 + (1 + 2 * k)) = (k + 1) * (2 * (l + 1)) by ring] at g
      obtain ⟨f, w087246, w105579⟩ := w807418 _ _ g.1.1 g.2 (v568754.w558391.w013419 lv ch nu M0 b v (v568754.w271985 b.w499379 (X i * X t ^ (2 * k))).2 g.2 fun y => by simp)
      obtain ⟨e, P, Q, s1, s2, w624511, w886459⟩ := f2 _ f w087246 _ (mem x u)
      refine ⟨e, P, Q, s1, s2, w624511, fun y w => (w287158 y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [w207706 y F h, w228282.w145791 s1, w228282.w145791 s2, ← w886459 y F h, w105579 y F h, pow_add _ e, pow_mul _ (k + 1)]
      simp only [map_mul, map_pow, eval_X]
      field_simp
    choose e P Q s1 s2 w624511 w886459 using this
    have q : ∀ y ∈ D.X, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) =
        θ y t * (θ y i * θ y t ^ (2 * k)) * ∏ j, eval (Θ y) (Q j) := fun y w i => by
      rw [map_mul, map_prod, ← w886459 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
    refine ⟨fun z => w457948.ne (z ▸ mem x u), t, ∑ j, e j + 2 * (l + 1), fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
      (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o (mul_ne_zero o (pow_ne_zero _ o))) (Finset.prod_ne_zero_iff.2 fun j _ => w624511 j)),
      fun y w => ⟨fun i => ?_, fun z => left_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
    · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
      exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
    · rw [q y w, q y w]; ring
  refine ⟨Θ, k + 1, a, w230848, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨w456038, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, w136914⟩, w495459 w136914 a3, ?_⟩
  obtain ⟨P₀, z0, w617143, w020316⟩ := w457948.alg
  obtain ⟨𝓔, 𝓧, w209388, w574720⟩ := w457948.eqn
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.w377051 (w685942 (l := l) (w693945.w641148 (j := 2) B) (w693945.v381367 w457948.card) (w693945.v381367 (by omega)) (w313822 B z0 w617143 w020316) fun P h =>
    ⟨w693945.v381367 (w209388 P h).1, fun m => ((w209388 P h).2 m).trans (Nat.cast_le.2 (w693945.v381367 le_rfl))⟩) (w693945.w400815.trans_le (w693945.w743159 (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, w574720.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (w574720.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (v644959 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end w399838.w909238.w813371
