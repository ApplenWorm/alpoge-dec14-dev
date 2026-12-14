import P.M86950
import P.M07179
import P.M94257
import P.M93450
set_option autoImplicit false

namespace w858682.G
open MvPolynomial w955610 E291425 w740347 w456828 w456828.C Function
open w955610.w496948 (w278811 w780236)
open w901613.K (v857391 Top w662836 v658437)
open w740347.w761908 (w617739 w089291 w156598)
open w740347.v035323 (v644959 w279976)
attribute [local irreducible] w731930
variable {M δ e n x r : ℕ} {p : Ideal (w387038 M w687479)} {S : w624930.v035323.w114112 (M := M) v818239 δ e n} {Ω : Type} [Field Ω] [Algebra w687479 Ω] {z : Fin (M + 1) → Ω}

def V (S : w624930.v035323.w114112 (M := M) v818239 δ e n) (x : ℕ) : Set (w387038 M w687479) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, w812906 (v644959 S.g) δ x a → eval a P = 0}
def w686899 (S : w624930.v035323.w114112 (M := M) v818239 δ e n) (x r : ℕ) : Set (Ideal (w387038 M w687479)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem w686899.v034485 {x' : ℕ} (h : x ≤ x') : w686899 S x' r ⊆ w686899 S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem w280238 : w901613.K.w943908 (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem w390991 {u : Fin r → Fin (M + 1)} : v658437 (z ∘ u) ↔ ∀ P, rename u P ∈ w001567 w687479 z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem w346331 : w001567 w687479 z ∈ w686899 S x r ↔ w662836 (V S x) z ∧ (r : ℕ∞) ≤ v857391 w687479 z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (w901613.K.w611526.1 (w390991.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, w390991.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : w686899 S x (r + 1) = ∅) (m : w001567 w687479 z ∈ w686899 S x r) : Top (V S x) z := ⟨(w346331.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (w346331.2 ⟨o, by exact_mod_cast k⟩))) (w346331.1 m).2⟩
theorem w857491 {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := w560616 6 0 ((Le.v570375 (w433651 _ _)).pow (.v558824 h
  ((((Le.mul Le.v952775 (Le.v570375 (w433651 _ _))).v558824 h').add Le.v952775).pow ((Le.mul (a := 1024) (b := 1024) Le.v952775 Le.v952775).v558824 (by norm_num)))))
theorem w361913 (l : M + 2 ≤ x) (h : w686899 S x (r + 1) = ∅) : (w686899 S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := w901613.K.v191352.w834115 (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (w280238 (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (w857491 b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := w278811 p m.1
  exact g L z (top h m)
theorem v709014 (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : w387038 M w687479, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra w687479 L] (w : Fin (M + 1) → L), w662836 (V S x) w → w617739 w ρ ≠ 0 → ∀ P ∈ w001567 w687479 z, w617739 w P = 0 := by
  obtain ⟨c, b, g⟩ := w901613.K.v191352.w311688 (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) w280238 t
  refine ⟨ρ, a.trans (w857491 b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := w687479)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := w687479) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (w850366 w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem w974032 {P : w387038 M w687479} (h : w617739 z P = 0) : aeval z P = 0 := by
  simpa [h] using (w089291 (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (w001567 w687479 z) := fun P m j =>
  let ⟨_, _, a, b⟩ := v709014 l t
  (w156598 P j).symm.trans (by rw [b Ω z t.1 (mt w974032 a) P m, Polynomial.coeff_zero])

variable (A : w624930.v035323.w114112 (M := M) v818239 δ e n)
theorem v253188 (l : e ≤ x) {a : w858682.w480226 M} (o : w662836 (V A x) a) (h : v644959 A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : w686899 A x (r + 1) = ∅) (m : p ∈ w686899 A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ w686899 A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := w278811 p m.1
  have t := top h (w686899.v034485 (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (w001567 w687479 z).comap (bind₁ A.g) = w001567 w687479 (v987712 A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine w346331.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (w279976 _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (w346331.1 m).2.trans (w901613.K.w608003 ?_)⟩
  obtain ⟨N, g, c⟩ := v879065.v707840 (I := w001567 w687479 z) (F := A.g) fun a o => v253188 A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine w901613.K.w571802.2 (w955610.w496948.w186760 _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (v879065.w530251 O z i).trans ((pow_le_one_iff (by omega)).1 ((v879065.v798554 (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem w312980 (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : w686899 A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc w687479 := fun a => (RatFunc.X : RatFunc w687479) • (algebraMap w687479 _ ∘ (A.u a).1)
  have ev : ∀ a {P : w387038 M w687479} {d}, P.IsHomogeneous d → (P ∈ w001567 w687479 (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [w780236, E291425.w399216 u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := w686899 A x 1) (f := fun a => w001567 w687479 (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (w812906.mono l' ((A.w942729 a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, w390991.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap w687479 _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (w361913 l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem v480059 (l : ℕ) : ∃ g : Fin (M + 1) → w387038 M w687479, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ v644959 g = (v644959 A.g)^[l] ∧
    ∀ p : Ideal (w387038 M w687479), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X w687479 j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => w279976 g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem v956908 (cut : w602770) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : w686899 A x (r + 2 + 1) = ∅)
    (ne : (w686899 A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : w886607 M κ δ'), D.v364617 (T 40 x) G := by
  have x1 := w433651 40 x
  have w979360 := hG.trans (w433651 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ w686899 A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ w686899 A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : w858682.w480226 M, p ≤ w001567 w687479 a → (v644959 A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (w686899.v034485 (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => v253188 A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (w279976 A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, w450000, w456038, w855738⟩ : ∃ p k, p ∈ w686899 A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (w686899.v034485 (w560616 3 9 (((Le.v570375 (by omega)).pow
      (Le.v570375 ((w161764 a).trans w979360))).mul (Le.v570375 le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => w686899.v034485 ((x1.trans w979360).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (w361913 (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := w686899.v034485 (up _) st
  have m := w686899.v034485 (x1.trans w979360) st
  obtain ⟨g, g1, g2, w731638⟩ := v480059 A k
  obtain ⟨L, _, _, z, rfl, -⟩ := w278811 p m.1
  have t := top h m
  have w614456 : M + δ ^ k ≤ T 40 x := w560616 3 6 ((Le.v570375 (w718892 6)).add ((Le.v570375 (w718892 6)).pow (Le.v570375 w456038)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg w687479 (w387038 M w687479 ⧸ w001567 w687479 z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ w687479 (w001567 w687479 z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ w001567 w687479 z, bind₁ g P ∈ w001567 w687479 z := fun P a => ((w731638 _).symm.trans w855738).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow w450000.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, w614456, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, w630743, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := w901613.K.v191352.w409968 (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((w346331.1 m).2.trans (w901613.K.w072893 z))
    refine cut w687479 L _ _ (T 6 x) (z ∘ u) z ⟨w390991.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact w560616 1 0 ((Le.v570375 (w718892 0)).add (Le.v570375 (w718892 0))), fun i => ?_⟩ w687479 a
      fun P w y => v P w (y.trans (w177507 40 le_rfl))
    obtain ⟨χ, c1, c2, w915672⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) w280238 t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), w390991.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (w857491 b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← w915672]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, w812906.v665726⟩
    obtain ⟨p', p1, p2⟩ := v035323.w425222 (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : v644959 g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [w780236, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, w080042⟩ := v709014 (by omega) t
  obtain ⟨i, w674330, w399631⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, w560616 1 0 ((Le.v570375 (w718892 0 w630743)).add (Le.v570375 (w718892 0 ((Finset.mem_range_succ_iff.1 w674330).trans
    ((w161764 r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => w974032 (w080042 w687479 a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans w979360))) (fun s => w ((w156598 ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 w399631
  show w812906 (v644959 g) _ G a
  rw [g2]
  exact (v'.mono (w433651 9 G)).v480059 k

theorem v040221 (cut : w602770) : w883958 := fun G _ le M δ e n k₀ two l w641148 A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (v950947 G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := v950947 G) (fun x => (w433651 40 x).trans ((le _).trans (w433651 12 _))) i
  have step : ∀ x r, k₀ ≤ x → w686899 A x (r + 2 + 1) = ∅ → w686899 A (v950947 G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := v956908 A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → w686899 A ((v950947 G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := w278811 p m.1
      have := Nat.cast_le.1 ((w346331.1 m).2.trans (w901613.K.w072893 z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (v950947 G)^[M] k₀ ≤ (v950947 G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (w312980 A (by omega) ((c.trans ((w433651 9 _).trans w641148)).trans n.le_succ) (this M 0 rfl)).not_ge ((w459084 (by omega) c).trans w641148)

end w858682.G
