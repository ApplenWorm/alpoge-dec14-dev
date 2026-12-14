module
public import P.M88451
public import P.M04981
public import P.M93490
public import P.M67079
public import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w265599

open MvPolynomial w439130.V.w618655 Fintype w827218

section
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {X : L}

theorem w454125 (M : v827334 s ρ w θ u v X n) :
    aeval (w382262 M.ℓ ρ θ u (w223371 X w)) M.Δ ≠ 0 := by
  intro h
  apply M.ne_zero.2.2.1
  have h' : aeval (w382262 M.ℓ ρ θ u (w223371 X w)) (map (Int.castRingHom ℚ) M.Δ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact h
  have h0 := M.indep.eq_zero_of_aeval_eq_zero _ h'
  exact map_injective _ Int.cast_injective (by rw [h0, map_zero])

theorem w319201 (M : v827334 s ρ w θ u v X n) : M.v080867 ∘ M.base = w382262 M.ℓ ρ θ u (w223371 X w) := by
  funext j
  simp only [Function.comp_apply, v827334.v080867, M.w964081.1 j]
  exact mul_div_cancel_left₀ _ (w454125 M)

theorem w222027 (M : v827334 s ρ w θ u v X n) (i : ℕ) : aeval M.v080867 (M.rel i) = 0 := by
  have hmem : map (Int.castRingHom ℚ) (M.rel i) ∈ RingHom.ker (aeval (R := ℚ) M.v080867) := by
    rw [show RingHom.ker (aeval (R := ℚ) M.v080867) = _ from M.relations]
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap] at hmem
  exact hmem

theorem w610069 (M : v827334 s ρ w θ u v X n) (k : Fin M.N) :
    IsIntegral (w364882.w978860 (M.v080867 ∘ M.base)) (M.v080867 k) := by
  rw [w319201]
  set t := w382262 M.ℓ ρ θ u (w223371 X w)
  let φ : MvPolynomial (Fin (n + 2)) ℤ →+* w364882.w978860 t :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : w364882.w978860 t)).toRingHom
  refine ⟨(M.eqn k).map φ, (M.monic.2 k).map φ, ?_⟩
  have hφ : (algebraMap (w364882.w978860 t) L).comp φ = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [φ]
  rw [Polynomial.eval₂_map, hφ]
  exact M.w275331 k

end

theorem w437928 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

abbrev v185394 (N s n : ℕ) : Type :=
  Fin s ⊕ (Unit ⊕ {p : (B : Finset (Fin N)) × (B → Fin s) // p.1.card + (n + 2) = N})

def v220501 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) : v185394 N s n → MvPolynomial (Fin N) ℤ
  | .inl i => rel i
  | .inr (.inl _) => rename b Δ
  | .inr (.inr p) => v015178 rel p.1.1 fun i => (p.1.2 i : ℕ)

def w356441 {σ : Type} (r : MvPolynomial σ ℤ) (rel : ℕ → MvPolynomial σ ℤ) : ℕ → MvPolynomial σ ℤ
  | 0 => r
  | i + 1 => rel i

theorem w428521 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hrel : ∀ i, s ≤ i → rel i = 0) :
    Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪ {map (Int.castRingHom ℚ) (rename b Δ)} ∪
      {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (v015178 rel B e)}) ≤
    w364882.w021699 ℚ (v220501 (s := s) rel b Δ) := by
  rw [Ideal.span_le]
  rintro p ((⟨i, rfl⟩ | rfl) | ⟨B, e, hB, rfl⟩)
  · by_cases hi : i < s
    · exact Ideal.subset_span ⟨.inl ⟨i, hi⟩, rfl⟩
    · show map _ (rel i) ∈ _
      rw [hrel i (not_lt.mp hi), map_zero]; exact zero_mem _
  · exact Ideal.subset_span ⟨.inr (.inl ()), rfl⟩
  · by_cases he : ∀ i, e i < s
    · exact Ideal.subset_span ⟨.inr (.inr ⟨⟨B, fun i => ⟨e i, he i⟩⟩, hB⟩), rfl⟩
    · push_neg at he
      obtain ⟨i, hi⟩ := he
      have h0 : v015178 rel B e = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hrel _ hi]
      rw [h0, map_zero]; exact zero_mem _

theorem w156920 (N s n : ℕ) : card (v185394 N s n) ≤ s + 1 + 2 ^ N * (s + 1) ^ N := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 := Fintype.card_subtype_le (fun p : (B : Finset (Fin N)) × (B → Fin s) => p.1.card + (n + 2) = N)
  have h2 : card ((B : Finset (Fin N)) × (B → Fin s)) ≤ 2 ^ N * (s + 1) ^ N := by
    rw [Fintype.card_sigma]
    calc ∑ B : Finset (Fin N), card (B → Fin s) ≤ ∑ _B : Finset (Fin N), (s + 1) ^ N := by
          refine Finset.sum_le_sum fun B _ => ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          calc s ^ B.card ≤ (s + 1) ^ B.card := Nat.pow_le_pow_left (Nat.le_succ s) _
            _ ≤ (s + 1) ^ N := Nat.pow_le_pow_right (Nat.succ_pos s) (by simpa using B.card_le_univ)
      _ = 2 ^ N * (s + 1) ^ N := by simp [Finset.card_univ, Fintype.card_finset]
  omega

theorem w936742 {N s n : ℕ} (rel : ℕ → MvPolynomial (Fin N) ℤ) (b : Fin (n + 2) → Fin N)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (hN : N ≤ s) (hrel : ∀ i, v992012 s (rel i)) (hΔ : v992012 s Δ)
    (j : v185394 N s n) : v992012 (s * (3 * s)) (v220501 rel b Δ j) := by
  have hs : s ≤ s * (3 * s) := by rcases Nat.eq_zero_or_pos s with h | h <;> [simp [h]; nlinarith]
  rcases j with i | _ | ⟨⟨B, e⟩, hB⟩
  · exact w437928 hs (hrel i)
  · exact w437928 hs ((w951798 (Fin (n + 2)) (Fin N) s s Δ 0).2.2.2.2.2.2.2.2.2.1 hΔ b)
  · have w023342 : ∀ i j : B, v992012 (2 * s) (pderiv (j : Fin N) (rel (e i : ℕ))) := fun i j =>
      (w951798 (Fin N) (Fin N) s s (rel (e i : ℕ)) 0).2.2.2.2.2.2.2.2.1 (hrel _) j
    have w557112 := (w951798 (Fin N) B (2 * s) (2 * s) 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i : ℕ))) fun i j => w023342 i j
    have hB' : card B ≤ s := (Fintype.card_coe B ▸ B.card_le_univ.trans (by simpa using hN))
    refine w437928 ?_ w557112
    calc card B * (2 * s + card B) ≤ s * (2 * s + s) := Nat.mul_le_mul hB' (by omega)
      _ = s * (3 * s) := by ring

theorem v022012 {G : ℕ → ℕ} (hG : w767388 G) (s : ℕ) :
    s + s + 1 + (s + 1 + 2 ^ s * (s + 1) ^ s) ≤ G^[6] s ∧ s * (3 * s) ≤ G^[6] s := by
  have h0 : s ≤ G^[0] s := le_rfl
  have hs1 : s + 1 ≤ G^[1] s := hG.w877084 1 s
  have hs : s ≤ G^[1] s := hG.w016201 1 s
  have hp : (s + 1) ^ s ≤ G^[2] s := hG.v049081 hs1 hs
  have h2 : 2 ^ s ≤ G^[2] s := hG.up (hG.w089393 h0) (by norm_num)
  have hm : 2 ^ s * (s + 1) ^ s ≤ G^[3] s := hG.v904578 h2 hp
  have w874173 : s + 1 ≤ G^[3] s := hG.up hs1 (by norm_num)
  have ha : s + 1 + 2 ^ s * (s + 1) ^ s ≤ G^[4] s := hG.v707039 w874173 hm
  have hss : s + s + 1 ≤ s + 1 + 2 ^ s * (s + 1) ^ s := by
    have h3 := Nat.lt_two_pow_self (n := s)
    have h4 : 1 ≤ (s + 1) ^ s := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hss' : s + s ≤ G^[1] s := hG.v707039 h0 h0
  have h3s : s + s + s ≤ G^[2] s := hG.v707039 hss' hs
  refine ⟨hG.up (hG.v707039 (hss.trans ha) ha) (by norm_num), hG.up ?_ (by norm_num : 3 ≤ 6)⟩
  calc s * (3 * s) = s * (s + s + s) := by ring
    _ ≤ G^[3] s := hG.v904578 (hG.up hs (by norm_num)) h3s

theorem w285839 (hE : w527292) (hS : w171121) : w265599 := by
  intro w159613 G hG w564485 s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M hΔ
  obtain ⟨hn, -, w241705, -, -, -, w679712, -, w170880, w499321⟩ := M.size
  obtain ⟨r₀, hr₀, w489349⟩ := hE w159613 L M.N n M.v080867 M.base M.rel M.Δ
    (by rw [w319201]; exact M.indep) (w610069 M) M.closed M.relations hΔ
  have w240261 := v022012 hG s
  have hcard : M.N + (n + 1) + card (v185394 M.N s n) ≤ G^[6] s := by
    have hc := w156920 M.N s n
    have w462571 : 2 ^ M.N * (s + 1) ^ M.N ≤ 2 ^ s * (s + 1) ^ s :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) w679712) (Nat.pow_le_pow_right (by omega) w679712)
    have := w240261.1
    omega
  have hbdd : ∀ j, v992012 (G^[6] s) (v220501 (s := s) M.rel M.base M.Δ j) :=
    fun j => w437928 w240261.2 (w936742 _ _ _ w679712 w170880 w241705 j)
  obtain ⟨res, w354899, w373694, w671394⟩ := hS G hG w564485.2.1 (G^[6] s) M.N (n + 1) (v185394 M.N s n)
    (v220501 (s := s) M.rel M.base M.Δ) (M.base ∘ Fin.succ) hcard hbdd
    ⟨r₀, hr₀, w428521 M.rel M.base M.Δ w499321 w489349⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp w671394
  set w595347 := rename (M.base ∘ Fin.succ) res -
    ∑ j : Unit ⊕ {p : (B : Finset (Fin M.N)) × (B → Fin s) // p.1.card + (n + 2) = M.N},
      c (.inr j) * v220501 (s := s) M.rel M.base M.Δ (.inr j) with w926782
  have h0 : w595347 = ∑ i : Fin s, c (.inl i) * M.rel i := by
    rw [w926782, ← hc, Fintype.sum_sum_type, add_sub_cancel_right]
    rfl
  refine ⟨{ res := res, rel := w356441 w595347 M.rel, size := ?_, ne_zero := w354899, w018069 := ?_, smooth := ?_ }⟩
  · refine w437928 ?_ w373694
    rw [← Function.iterate_add_apply]
    exact hG.w324033 (by norm_num) le_rfl
  · rintro (_ | i)
    · simp [w356441, h0, w222027]
    · exact w222027 M i
  · intro k _ z hz w398841 w021133
    have w333658 : aeval z w595347 = 0 := hz 0
    rw [w926782, map_sub, Fintype.sum_sum_type, Fintype.sum_unique, map_add, sub_add_eq_sub_sub] at w333658
    have w870431 : aeval z (c (.inr (.inl default)) * v220501 (s := s) M.rel M.base M.Δ (.inr (.inl default))) = 0 := by
      rw [map_mul]
      simp only [v220501, aeval_rename]
      rw [w398841, mul_zero]
    rw [w870431, sub_zero, sub_eq_zero, aeval_rename] at w333658
    rw [w333658] at w021133
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa using w021133)
    have hm := right_ne_zero_of_mul hp
    refine ⟨p.1.1, fun i => (p.1.2 i : ℕ) + 1, by rw [Fintype.card_fin]; exact p.2, ?_⟩
    have w557112 : (Matrix.of fun i j : p.1.1 => aeval z (pderiv (j : Fin M.N)
        (w356441 w595347 M.rel ((p.1.2 i : ℕ) + 1)))).det = aeval z (v015178 M.rel p.1.1 fun i => (p.1.2 i : ℕ)) := by
      rw [v015178, AlgHom.map_det]; rfl
    rw [w557112]; exact hm

end w439130.w611278.w960669.w265599

namespace w439130.w611278.w960669

public theorem w473868 : w827218.w265599 :=
  w265599.w285839 w265599.w182255.w716108
    w265599.w920247.w848909

end w439130.w611278.w960669
