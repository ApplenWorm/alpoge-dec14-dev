module
public import P.M92958
public import P.M86623
public import P.M63108
public import P.M10191
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open NumberField MvPolynomial w328444

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem w587752 {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : v686540 a θ p) (hab : a ≤ b) :
    v686540 b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (w439130.V.w618655.w951798 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem w516445 (θ : k) (j : Fin (n + 1)) : v686540 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := w439130.V.w618655.w951798 (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [w607049.w809924]⟩

private theorem w290893 (a : ℕ) : v686540 a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := w439130.V.w618655.w951798 (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [w607049.w809924]⟩

private theorem w779533 {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : v686540 a θ p) (h' : v686540 b θ p') :
    v686540 (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := w439130.V.w618655.w951798 _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [w607049.w809924]⟩

private theorem w108425 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : v686540 a θ p) (e : ℕ) :
    v686540 (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := w439130.V.w618655.w951798 _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [w607049.w809924]⟩

private theorem w714775 {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : v686540 a θ p) : v686540 a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := w439130.V.w618655.w951798 _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [w607049.w809924]⟩

private theorem w492586 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : v686540 a θ p) (h' : v686540 a θ p') :
    v686540 (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := w439130.V.w618655.w951798 _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [w607049.w809924]⟩

private theorem w118717 {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : v686540 a θ p) (h' : v686540 a θ p') :
    v686540 (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact w492586 h (w714775 h')

private theorem w067796 {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, v686540 a θ (f i)) : v686540 (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    w439130.V.w618655.w951798 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [w607049.w809924] at hqs ⊢
  simp [hqs]

private theorem w250435 {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, v686540 a θ (f i)) : v686540 (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    w439130.V.w618655.w951798 (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [w607049.w809924] at hqs ⊢
  simp [hqs]

private theorem w090439 {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    w607049.w809924 θ (rename (Option.map f) q) = rename f (w607049.w809924 θ q) := by
  simp only [w607049.w809924]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem w904758 {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : v686540 a θ p) : v686540 a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    w439130.V.w618655.w951798 (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, w090439 f q⟩

end Sized

private theorem w548430 {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem w797177 {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => w548430 hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem w103675 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (w795580 : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (v115311 σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((w797177 _ (w795580 i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem w894557 {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ w738265 g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have w341115 : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : w738265 g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold w738265; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ w341115

theorem w689006 {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (w795580 : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (v115311 σ) ≤ w738265 g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := w894557 (by omega) (w103675 hcard hr w795580)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem w044532 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : w473788 ρ} (h : w605312 g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (w795580 : ∀ i, (σ i).totalDegree ≤ g) :
    w605312 (w738265 g) θ (Sum.elim (eqns ρ) (v220501 k σ)) (v243971 (w911782 (v115311 σ) ω) (v220501 k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, w611074, w741145⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, w298011, w082438, hPQ, w146387, hQ⟩ := w894557 (by omega) (w103675 hcard hr w795580)
  have w038899 : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ w146387
  have w943554 : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos w146387 w146387)
  have w742067 : 34 ≤ w738265 g := by linarith only [hQ, w943554, w038899, w146387]
  have w295084 : g ≤ w738265 g := by linarith only [hQ, w943554, w038899, w298011]
  have hN : (r + 1) * (Fintype.card (v115311 σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (w439130.V.w618655.w951798 Unit Unit g _ μ μ).1 w295084 w611074, w741145⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (v115311 σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (v115311 σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, w943554, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, w943554, hQ]
  · show ω.M + 1 ≤ w738265 g
    omega
  · show ω.g + Fintype.card (v115311 σ × Fin 2) ≤ w738265 g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, w298011, w082438, w038899, w943554, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact w587752 (w118717 (w779533 (w516445 θ _) (w516445 θ _)) (w779533 (w516445 θ _) (w516445 θ _)))
        (by omega)
    · exact w587752 (w904758 _ (hρ i)) w295084
    · refine w587752 (?_ : v686540 3 θ (v748800 (k := k) l s t)) (by omega)
      fin_cases t
      · show v686540 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact w118717 (w779533 (w516445 θ _) (w516445 θ _)) (w587752 (w108425 (w516445 θ _) 2) (by norm_num))
      · show v686540 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact w118717 (w492586 (w516445 θ _) (w516445 θ _)) (w587752 (w516445 θ _) (by norm_num))
      · show v686540 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact w118717 (w779533 (w516445 θ _) (w516445 θ _)) (w587752 (w108425 (w516445 θ _) 2) (by norm_num))
    · show v686540 _ θ (v220501 k σ p)
      rw [v220501, ← Finset.sum_coe_sort]
      refine w587752 (w067796 fun α => w779533 (w516445 θ _)
        (w250435 fun m => w587752 (b := g) (w108425 (w516445 θ _) _) ?_)) ?_
      · rw [mul_one]
        exact w548430 (w795580 p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := w797177 (σ p.2) (w795580 p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have w840286 : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) w298011
        linarith only [hs, hs', w840286, w038899, w943554, hQ, w146387]
  · intro a j j'
    show v686540 _ θ (coeff (S := v115311 σ) ω a j j')
    unfold coeff
    split
    · unfold w721920
      split_ifs
      · exact w587752 (w779533 (w516445 θ _) (w904758 _ (hc _ _ _))) (by omega)
      · exact w290893 _
    · unfold w092649
      split_ifs
      · exact w587752 (w714775 (w108425 (w516445 θ _) _)) (by omega)
      · exact w587752 (w779533 (w108425 (w516445 θ _) _) (w516445 θ _)) (by omega)
      · exact w587752 (w108425 (w516445 θ _) _) (by omega)
      · exact w290893 _

end w387988.w430892.w064250
