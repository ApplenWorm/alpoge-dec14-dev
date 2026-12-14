import P.M54443
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

theorem w699272 {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (w911673 : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem w260393 (γ : w161820 H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, v757584]
  | succ k ih => rw [pow_succ, ih, γ.w843118 hi, Nat.cast_succ, add_mul, one_mul]
theorem w869345 (γ : w161820 H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.w778835 i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (w427199 n R)}
theorem w517156 (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  w935568 (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from w956639 (H := H) φ ν u ▸ w821735 ν _) h
theorem w112899.w716939 (γ : w112899 H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ w938593 H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := w566256 (H := H) (v836415 Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.tow161820.v233583 (v674825 Λ) nd hs ((w340474 γ.tow161820).1 h)
  rw [w945853 _ γ.two] at e
  have := ((γ.map φ).tow161820.v233583 (v674825 Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (w646749 s).symm⟩
  exact w255173 fun i p => k i _ (w123341 ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem w112899.v569334 [IsLocalRing R] [Nontrivial R'] (γ : w112899 H R) (w641148 : w213321 H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := w086024 γ.tow161820 h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := w641148 1 g h (w952275 f fun a b c z => (z.map φ).ne_zero
    ((w536605 e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have w560602 := w486795 (w546576 γ.w739279) a3
  have w747348 : φ.mapMatrix u ∈ w938593 H Λ ⊤ (-1) := w785547 φ γ.two a1
  have w583709 : φ.mapMatrix u' ∈ w938593 H Λ ⊤ 1 := w785547 φ γ.two a2
  obtain ⟨v, v1, v2⟩ := w340419 γ'.tow161820 w747348
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.w118672 w762015 (by rw [one_mul, mul_one, w551607]) (w202949 (w517156 φ w560602)) (w115973 (w517156 φ w560602)) v1 w583709 e1
  rw [← e2, mul_one, one_mul] at e1
  have w694113 := w653124 γ'.tow161820 w583709 (e1 ▸ v1)
  rw [← e2, w694113, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.w716939 φ k a1 e) (t m w560602 e2.symm)) (γ.w716939 φ k a2 w694113)
end
theorem w862089 {I : Ideal R} : w095252 I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (w536605 h a b)⟩
theorem w255780 (γ : w112899 H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (w911673 : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : w095252 (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← w124579 ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, w699272 hp w911673 e1 e2 (w869345 (γ.map ψ).tow161820 hi _), sub_add_cancel, ← w124579 ψ γ.two, ← map_pow, w260393 γ.tow161820 hi]
theorem w112899.w405855 [IsLocalRing R] (γ : w112899 H R) (w641148 : w213321 H R Λ) {p : ℕ} (hp : p.Prime) (w911673 : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (w427199 n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, w095252 (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, w095252 (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', w624511, w886459⟩ := w086024 γ.tow161820 (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.v569334 _ w641148 key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem w624511 hg) (by
      rw [map_mul, w862089.1 s2, ← map_mul, mul_eq_one_comm.1 w886459, map_one])
    exact ⟨_, mul_mem s1 r1, w862089.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, w886459, one_mul])⟩
  intro i a p1 p2 w042049
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 w042049)
  obtain ⟨r, r1, r2⟩ := h _ (w808477 (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (w255780 γ ψ hp w911673 ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem w311979 (w641148 : w710439) : w640954 := fun n l H σ => by
  obtain ⟨c, hc⟩ := w948242 w641148 σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, w095252 (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.w405855 (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end w581521.w476069.v011509
