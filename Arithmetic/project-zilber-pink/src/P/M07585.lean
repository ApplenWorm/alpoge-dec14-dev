import P.M11612

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w063846
open w933418 (w940399 v159054 v083616 v209447)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {M L L' : ℕ} {α : w427199 D.n ℚ} {κ : w427199 D.n (w119390 p)}
  {y : w295602 D.n ℝ} {γ : w473129 D.n}

theorem w078988 {a : w873598 e L} {ξ E i f} (c : v209447 a i f) (u : a.w662836 ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem w952044 {a : w873598 e L} {b : w873598 e L'} {ξ w005195 E E' i f i' f'} (g : γ ∈ D.w499190 3) (c : v209447 a i f) (c' : v209447 b i' f')
    (u : a.w662836 ξ y E) (u' : b.w662836 w005195 (v089970 γ y) E') (l l') : ξ (f l) * w005195 (f' l') = ξ (f l') * w005195 (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (w073508 (w238020 u)) _ (w073508 (w238020 u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * w005195 (f' l') = ξ (f l') * w005195 (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem w899202 (h3 : 3 < p) (l : 3 ∣ L) {a b : w873598 e L} {ξ w005195 Γ} (k : κ ∈ w784683 D p 3) (t : w279396 e 0 a b κ α y ξ w005195 Γ) :
    ∃ γ ∈ D.w499190 3, α = w430843 γ :=
  w728312 t.1 (Nat.coprime_one_left p) three_pos (w915672 h3) (w295128 t.1 (w557443 three_pos (w917721 (w218201 l t.2.1) (by
    rw [w410623]; exact k.2.1))))
theorem w305471 (h3 : 3 < p) (c : M.Coprime p) {a : w873598 e (3 * M)} {ξ w005195 E E'} (g : γ ∈ D.w499190 3) (u : a.w662836 ξ y E)
    (u' : a.w662836 w005195 (v089970 γ y) E') (n : w237649 ξ w005195) : γ ∈ D.w499190 (3 * M) ∧ ξ = w005195 ∧ E' * v083616 (w430843 γ) = E := by
  have g' := (((e.w883369.w719260 M 0 c).1 y y (w925025 (w238020 u))).2 γ g (w972745 (w679049 u u' n))).1
  have v := w570223 g' u'
  obtain rfl := ((a.w739387 ξ y E u y).1 (w925025 (w238020 u))).unique ⟨⟨E, u⟩, w237649.v419109⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, w823089 h3 (dvd_mul_right _ _) v u⟩
theorem w113350 {R : Type} [CommRing R] {ξ w005195 : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - w005195 s) : w237649 ξ w005195 := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - w005195 s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem w576060 (f670928 : w015664) {a : w873598 e L} (m : a ∈ e.𝒜 L) {i f} (c : v209447 a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, w368920⟩ := e.w369873.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := f670928 _ _ _ w368920
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (w584435 p T) x (w581521.w568236.v011502 x)
  have r : (Set.range fun j => Ideal.Quotient.mk (w584435 p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem w302635 {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((w669836 x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem w774275 (f670928 : w015664) (h3 : 3 < p) (c : M.Coprime p) {a : w873598 e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.w499190 3, ∀ ξ w005195 y E E', a.w662836 ξ y E → a.w662836 w005195 (v089970 γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * w005195 (u' l) ∨ γ ∈ D.w499190 (3 * M) ∧ ξ = w005195 ∧ E' * v083616 (w430843 γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.w369873.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := w576060 f670928 m o
  refine ⟨n, u, u', h, fun γ g ξ w005195 y E E' v v' => (w302635 h (k _ ξ w005195 fun j => ?_)).imp_right fun w => w305471 h3 c g v v' (w113350 w)⟩
  have := w952044 g o o v v' j i
  rw [w078988 o v, w078988 o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem v709014 (f670928 : w015664) : w973852 := w220504 fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (v750018 pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ w005195 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := w899202 h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, w952044 g o o' u (w149260 γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := w774275 f670928 h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, w929197 (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => v750018 pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ w005195 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := w899202 h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ w005195 y E E' o (w149260 γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (w458016 o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (w917721 (w125699 t) (w977139 g' v387606)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end w581521.w556393
