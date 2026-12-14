module
public import P.M75717
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w195268 {σ : Type} {b b' : ℕ} (h : b ≤ b') {p : MvPolynomial σ ℤ} (hp : v992012 b p) :
    v992012 b' p :=
  (w951798 σ σ b b' p 0).1 h hp

private theorem w903527 {σ τ : Type} (f : σ → τ) {b : ℕ} {p : MvPolynomial σ ℤ} (hp : v992012 b p) :
    v992012 b (rename f p) :=
  (w951798 σ τ b b p 0).2.2.2.2.2.2.2.2.2.1 hp f

private theorem w562474 {σ : Type} (i : σ) {b : ℕ} {q : MvPolynomial σ ℤ} (hq : v992012 b q) :
    v992012 (b + 2) (1 - X i * q) := by
  have w984751 : v992012 (b + 1) (X i * q) := by
    have h := (w951798 σ σ 1 b (X i) q).2.2.2.2.2.2.1 ((w951798 σ σ 1 b (X i) q).2.2.1 i) hq
    rwa [add_comm] at h
  have hC : v992012 (b + 1) (C 1 : MvPolynomial σ ℤ) :=
    (w951798 σ σ (b + 1) 0 (C 1) 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : v992012 (b + 1) (-(X i * q)) := (w951798 σ σ (b + 1) 0 (X i * q) 0).2.2.2.2.1 w984751
  have h := (w951798 σ σ (b + 1) 0 (C 1) (-(X i * q))).2.2.2.2.2.1 hC hneg
  rwa [map_one, ← sub_eq_add_neg] at h

private theorem w104209 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) :
    e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem w559427 (P : w466598 g M) :
    v064536 (fun l => w415910 g (P.w763552 l)) = P.v714870 := by
  ext F
  change F ∈ RingHom.ker _ ↔ F ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.mem_ker]
  let e : w951984 g →+* w660187 g := w415910 g
  have h : aeval (fun l => w415910 g (P.w763552 l)) F = e (aeval P.w763552 F) :=
    (w104209 e P.w763552 F).symm
  rw [h, map_eq_zero_iff e e.injective]

private theorem w649057 {σ κ : Type} (J : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ j, f j ∈ J) (h : MvPolynomial σ ℤ) (n : ℕ)
    (hn : (n : MvPolynomial (σ ⊕ Unit) ℤ) ∈ Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h))) :
    ∃ e : ℕ, h ^ e * C (n : ℤ) ∈ J := by
  let R := MvPolynomial σ ℤ ⧸ J
  let hR : R := Ideal.Quotient.mk J h
  let L := Localization.Away hR
  let v : σ ⊕ Unit → L :=
    Sum.elim (fun i => algebraMap R L (Ideal.Quotient.mk J (X i))) fun _ => IsLocalization.Away.invSelf hR
  let ψ : MvPolynomial (σ ⊕ Unit) ℤ →+* L := eval₂Hom (Int.castRingHom L) v
  have hψ : ∀ p : MvPolynomial σ ℤ, ψ (rename Sum.inl p) = algebraMap R L (Ideal.Quotient.mk J p) := by
    intro p
    have e : eval₂Hom (Int.castRingHom L) (v ∘ Sum.inl) = (algebraMap R L).comp (Ideal.Quotient.mk J) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [v]
    simp only [ψ, coe_eval₂Hom, eval₂_rename]
    exact DFunLike.congr_fun e p
  have w441061 : Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h)) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases j with j | u
    · rw [Sum.elim_inl, hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
    · rw [Sum.elim_inr, map_sub, map_one, map_mul, hψ]
      simp only [ψ, coe_eval₂Hom, eval₂_X, v, Sum.elim_inr]
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h0 : algebraMap R L (n : R) = 0 := by
    have := w441061 hn
    rw [RingHom.mem_ker, map_natCast] at this
    rwa [map_natCast]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers hR) L _).mp h0
  obtain ⟨e, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow, map_natCast C, map_natCast]
  exact hm0

private theorem w710020 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s B : ℕ} (hsB : s ≤ B) (hI : Fintype.card P.v185394 ≤ B) (f : Fin (G s) → MvPolynomial P.v185394 ℤ)
    (hf : ∀ j, f j ∈ P.v714870 ∧ v992012 (G s) (f j))
    (hgen : ∀ F ∈ P.v714870, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f))
    {α : Type} [Fintype α] (hα : Fintype.card α ≤ B) (V : α → MvPolynomial P.v185394 ℤ) (w245832 : ∀ a, v992012 B (V a))
    (q : MvPolynomial P.v185394 ℤ) (hqb : v992012 B q) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hq : C (N₀ : ℤ) * q ∈ (P.v714870 ⊔ Ideal.span (Set.range V)).radical) :
    C (((G^[3] B)! : ℕ) : ℤ) * q ∈ (P.v714870 ⊔ Ideal.span (Set.range V)).radical := by
  classical
  set J := P.v714870 ⊔ Ideal.span (Set.range V) with w513829
  let F : (Fin (G s) ⊕ α) ⊕ Unit → MvPolynomial (P.v185394 ⊕ Unit) ℤ :=
    Sum.elim (fun j => rename Sum.inl (Sum.elim f V j)) fun _ => 1 - X (Sum.inr ()) * rename Sum.inl q
  have h2B : 2 * B + 2 ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  have hsum : G s + (2 * B + 2) ≤ G^[2] B := hG.v707039 (i := 1) (hG.1 hsB) h2B
  have w347809 : B + 2 ≤ G^[2] B := hG.w877084 2 B
  have w391614 : G s ≤ G^[2] B := by omega
  have hcard : Fintype.card (P.v185394 ⊕ Unit) + Fintype.card ((Fin (G s) ⊕ α) ⊕ Unit) ≤ G^[2] B := by
    have hI' := hI
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hI' ⊢
    omega
  have w700477 : ∀ j, v992012 (G^[2] B) (F j) := by
    rintro ((j | a) | u)
    · exact w903527 _ (w195268 w391614 (hf j).2)
    · exact w903527 _ (w195268 (by omega) (w245832 a))
    · exact w195268 w347809 (w562474 _ (w903527 _ hqb))
  have hz : ∀ x : P.v185394 ⊕ Unit → ℂ, ∃ j, aeval x (F j) ≠ 0 := by
    intro x
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have w994600 : ∀ p : MvPolynomial P.v185394 ℤ, aeval x (rename Sum.inl p) = aeval (x ∘ Sum.inl) p :=
      fun p => by rw [aeval_rename]
    have hfz : ∀ j, aeval (x ∘ Sum.inl) (f j) = 0 := fun j => by rw [← w994600]; exact hcon (Sum.inl (Sum.inl j))
    have w050157 : ∀ a, aeval (x ∘ Sum.inl) (V a) = 0 := fun a => by rw [← w994600]; exact hcon (Sum.inl (Sum.inr a))
    have w632629 : J ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.v185394 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun E hE => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun a => RingHom.mem_ker.mpr (w050157 a)))
      obtain ⟨a, ha⟩ := hgen E hE
      have hs : Ideal.span (Set.range f) ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.v185394 ℤ →ₐ[ℤ] ℂ) :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => RingHom.mem_ker.mpr (hfz j))
      have h0 := hs ha
      rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h0
      rw [RingHom.mem_ker]
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero _)
    obtain ⟨m, hm⟩ := hq
    have h1 := w632629 hm
    rw [RingHom.mem_ker, map_pow, map_mul, aeval_C] at h1
    have hqz : aeval (x ∘ Sum.inl) q = 0 := by
      refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left ?_
      simpa using hN₀.ne'
    have h3 := hcon (Sum.inr ())
    simp only [F, Sum.elim_inr, map_sub, map_one, map_mul, aeval_X, w994600, hqz, mul_zero, sub_zero] at h3
    exact one_ne_zero h3
  have hmem := (hT.2.1.2.2.2.1 (G^[2] B) (P.v185394 ⊕ Unit) ((Fin (G s) ⊕ α) ⊕ Unit) F hcard w700477 hz)
  have hN : G (G^[2] B) = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  rw [hN] at hmem
  have hF : F = Sum.elim (fun j => rename Sum.inl (Sum.elim f V j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl q := rfl
  rw [hF] at hmem
  obtain ⟨e, he⟩ := w649057 J (Sum.elim f V)
    (fun j => by
      rcases j with j | a
      · exact Ideal.mem_sup_left (hf j).1
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)) q _ hmem
  refine ⟨e + 1, ?_⟩
  have h : (C (((G^[3] B)! : ℕ) : ℤ) * q) ^ (e + 1) =
      (C (((G^[3] B)! : ℕ) : ℤ) ^ e * q) * (q ^ e * C (((G^[3] B)! : ℕ) : ℤ)) := by ring
  rw [h]
  exact J.mul_mem_left _ he

theorem w390541 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s B : ℕ} (hP : w340785 P s) (hsB : s ≤ B) (w926297 : w131898 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (w703229 : ∀ f, v992012 B (W f)) (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    (w826361 : ∀ E, v992012 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
      aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n))
    (w437142 : ∀ k, v992012 B (ch k))
:
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.v714870 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  obtain ⟨N₀, hN₀, w676328⟩ := P.w711683 w926297.2.2.2.2.2.2.2.1 hc W hW D hD ch hch
  obtain ⟨τ, _, y, hy, w887369⟩ := hP.sized
  have hc := w887369.2.1
  simp only [Fintype.card_sum, Fintype.card_option] at hc
  have hI : Fintype.card P.v185394 ≤ B := by simp only [Fintype.card_sum]; omega
  have hframe : Fintype.card (Frame g M) ≤ B := by omega
  have w564680 : Fintype.card (Fin g → w935068 g M) ≤ B := by omega
  obtain ⟨f, hf, hgen⟩ := hT.2.2.1 (w198150.mk (w660187 g) τ y hy) s P.v185394
    (fun l => w415910 g (P.w763552 l)) ⟨w887369.1, by simp only [Fintype.card_sum]; omega,
      fun l => w887369.2.2 (Sum.inl l)⟩
  rw [w559427] at hf hgen
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun k => ⟨?_, ?_⟩⟩
  · exact w710020 hG hT hsB hI f hf hgen hframe W w703229 (ch k) (w437142 k) hN₀ (w676328 k).1
  · exact w710020 hG hT hsB hI f hf hgen w564680 D w826361 (ch k) (w437142 k) hN₀ (w676328 k).2

end w439130.w611278.w808686
