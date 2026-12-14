module
public import P.M00268
import P.M97729

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module w764299

private def w645293 (N r : ℕ) : ℕ := 2 * N + r + 1

private def w295640 (N p r : ℕ) : ℕ := p * (N * N + 2 * w645293 N r)

private def w712640 (N p r : ℕ) : ℕ := (1 + N) * w295640 N p r + N

private def w256589 (N p r : ℕ) : ℕ := N * (N + 1) ^ (2 * N) + N * (2 * N * w712640 N p r)

private def w929506 (N p r : ℕ) : ℕ := p * (N * w256589 N p r + 2 * w645293 N r)

private def w859182 (N p b r : ℕ) : ℕ :=
  b * (N * (w929506 N p r + w256589 N p r) + 2 * w645293 N r)

private def w175720 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * w645293 N r) + w295640 N p r + w712640 N p r + w929506 N p r +
    w859182 N p b r

section Computability

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private lemma w284015 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma w224378 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma w204071 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

variable {N m p b r : α → ℕ}

private lemma w944771 (hN : Computable N) (hr : Computable r) :
    Computable fun a => w645293 (N a) (r a) := by
  unfold w645293
  exact w284015 (w284015 (w224378 (Computable.const 2) hN) hr)
    (Computable.const 1)

private lemma w320169 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => w295640 (N a) (p a) (r a) := by
  unfold w295640
  exact w224378 hp (w284015 (w224378 hN hN)
    (w224378 (Computable.const 2) (w944771 hN hr)))

private lemma w852019 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => w712640 (N a) (p a) (r a) := by
  unfold w712640
  exact w284015 (w224378 (w284015 (Computable.const 1) hN)
    (w320169 hN hp hr)) hN

private lemma w832089 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => w256589 (N a) (p a) (r a) := by
  unfold w256589
  exact w284015 (w224378 hN (w204071
    (w284015 hN (Computable.const 1)) (w224378 (Computable.const 2) hN)))
    (w224378 hN (w224378 (w224378 (Computable.const 2) hN)
      (w852019 hN hp hr)))

private lemma w564699 (hN : Computable N) (hp : Computable p)
    (hr : Computable r) : Computable fun a => w929506 (N a) (p a) (r a) := by
  unfold w929506
  exact w224378 hp (w284015
    (w224378 hN (w832089 hN hp hr))
    (w224378 (Computable.const 2) (w944771 hN hr)))

private lemma w626243 (hN : Computable N) (hp : Computable p) (hb : Computable b)
    (hr : Computable r) : Computable fun a => w859182 (N a) (p a) (b a) (r a) := by
  unfold w859182
  exact w224378 hb (w284015 (w224378 hN (w284015
    (w564699 hN hp hr) (w832089 hN hp hr)))
    (w224378 (Computable.const 2) (w944771 hN hr)))

private lemma w775205 (hN : Computable N) (hm : Computable m)
    (hp : Computable p) (hb : Computable b) (hr : Computable r) :
    Computable fun a => w175720 (N a) (m a) (p a) (b a) (r a) := by
  unfold w175720
  exact w284015 (w284015 (w284015 (w284015
    (w224378 hm (w284015 (Computable.const 0)
      (w224378 (Computable.const 2) (w944771 hN hr))))
    (w320169 hN hp hr)) (w852019 hN hp hr))
    (w564699 hN hp hr)) (w626243 hN hp hb hr)

end Computability

private lemma w692147 {c₀ w326116 FP w920562 FS w406886 : ℕ → ℕ}
    (w837767 : w400483 c₀ w326116) (w546811 : w047359 FP)
    (w681643 : w813327 w920562) (w493054 : w208152 FS)
    (w025041 : w191606 w406886) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.w016848 N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E w566773 w056596 w686899 w351293 w779472 CA C : ℝ} (hE : E = 2 * N + w406886 N + 1)
    (w056776 : w566773 = |(w326116 N : ℝ)| * (0 + 2 * E)) (w144644 : w056596 = |(FP N : ℝ)| * (N * N + 2 * E))
    (w222260 : w686899 = (1 + N) * w056596 + N)
    (w524708 : w351293 = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * w686899))
    (hCs : w779472 = |(FP N : ℝ)| * (N * w351293 + 2 * E))
    (hCA : CA = |(w920562 N : ℝ)| * (N * (w779472 + w351293) + 2 * E)) (hC : w566773 + w056596 + w686899 + w779472 + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : w950109 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.w846342 d K a₀ α t y → D.v806643 g t y → D.w439252 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.v779970 t y v] / finrank ℚ L' ≤ C₀ * (w256841 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.w392824 S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (w256841 t + 1) →
      ∃ w557457 : w950109 𝒞 L L', w557457.v806643 g t y ∧ w557457.w985714 S (c₀ N) t y ∧
        logHeight ![(1 : L'), w557457.w554041] / finrank ℚ L' ≤ C * (w256841 t + 1) ∧
        logHeight ![(1 : L), w557457.w456816] / finrank ℚ L ≤ C * (w256841 t + 1) ∧
        logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ C * (w256841 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), w557457.v779970 t y v] / finrank ℚ L' ≤ C * (w256841 t + 1)) ∧
        logHeight ![(1 : L'), w557457.G] / finrank ℚ L' ≤ C * (w256841 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), w557457.A f] / finrank ℚ L' ≤ C * (w256841 t + 1) := by
  have w944725 := (w837767 N d hd).2
  have hD := w025041 𝒞 N d hsize hd
  have w147088 := w493054 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, w467238, w101105, w287564, -, w214069, -, w556780, -, -⟩ := hsize
  have w030011 := w546811 N d 𝒞.θ hd w467238
  have w950382 := w546811 N d 𝒞.Φ hd w287564
  have hB := w681643 N d g 𝒞.Φ hd hg w287564
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w226095 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have w279872 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have w457561 : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast w467238
  have w597031 : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast w287564
  have w974297 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have w910205 : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast w974297
  have w076856 : 0 ≤ E := by rw [hE]; positivity
  have w022539 : 0 ≤ w566773 := by rw [w056776]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have w408911 : 0 ≤ w056596 := by
    rw [w144644]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg w595136 w595136) (by linarith))
  have w266490 : 0 ≤ w686899 := by rw [w222260]; exact add_nonneg (mul_nonneg (by linarith) w408911) w595136
  have w601955 : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have w814089 : 0 ≤ w351293 := by
    rw [w524708]; exact add_nonneg w601955 (mul_nonneg w595136 (mul_nonneg (by linarith) w266490))
  have w656579 : 0 ≤ w779472 := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg w595136 w814089) (by linarith))
  have w932360 : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg w595136 (add_nonneg w656579 w814089)) (by linarith))
  have w152082 : (K : ℝ) + |(w406886 N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have w355375 : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (w406886 N) : (0 : ℝ) ≤ w406886 N)]
  intro L L' _ _ _ _ _ t y D n S w926297 hvalid _ w167635 hSp _ w956764
  obtain ⟨w795580, hgen, hrel, -, w846707, ⟨f₀, hf₀⟩, hdisc⟩ := w926297
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, w256841 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at w167635 w956764 hdisc ⊢
  have w453616 : 1 ≤ Λ := by linarith
  have w437587 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have w244574 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) w795580
  have w718289 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w834145 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have w149994 := w238895 L
  have w607661 := w238895 L'
  have w974015 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (w406886 N : ℝ)]) w437587)
  have w695223 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right w355375 w437587
    nlinarith
  have w183884 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' w795580 t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold w256841
      field_simp
    have w539228 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have w681963 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg w718289.le w437587
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ w718289).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (w406886 N : ℝ)) P
    have w800264 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (w406886 N : ℝ)) P) w681963
    have w029086 := mul_le_mul_of_nonneg_right w152082 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ w834145, w539228]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have w389670 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact w394996 S hSp
  have w154345 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have w019127 : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, w411643, -, w404654, w196146⟩ := w944725 L w244574 S'
  obtain ⟨θ', w805784, -, w702590, w538822⟩ := w944725 L' w795580 S'
  rw [w389670] at w196146 w538822
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs w846707) (congr_fun h a₀)
  obtain ⟨l, w308160, w980384, w632006, hlh⟩ := w030011 L w244574 (fun a => D.s * t a) hu S'
  rw [w389670] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using w980384 a
  set x := 𝒞.w346830 (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, w946248, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero w308160 hDs)))
  obtain ⟨σ, w732630, w992307, w566970, w845741⟩ := w950382 L' w795580 _ hWx S'
  rw [w389670] at w845741
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [w732630] using this
  obtain ⟨A, w666939, hAint, w318764⟩ := hB L' w795580 _ S' hω w992307 w566970
  rw [w389670] at w318764
  have w604852 : logHeight ![(1 : L), l] / finrank ℚ L ≤ w056596 * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← w982173 (L' := L')]
      exact w167635 (Sum.inl a)
    have hX := w421802 hb
    have w703761 : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul w457561 w226095 w279872 w595136
      have := mul_le_mul_of_nonneg_right h1 w437587
      linarith
    have h := w821340 w718289 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) w149994
      w019127 hlh (a := N * N) (hX.trans w703761) w974015 w695223
    rw [w144644]
    exact h
  have w032092 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ w056596 * Λ := by
    rw [w982173]
    exact w604852
  have w005547 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ w686899 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.v668546 v * D.v779970 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.w346830, w950109.v779970, Cone.v668546, mul_pow, mul_assoc]
    have hw : (𝒞.v668546 v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.v668546, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.v668546, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (w214069 j)
        linarith
    have h1 := w533933 (algebraMap L L' l ^ 𝒞.v668546 v) (D.v779970 t y v)
    rw [w752197] at h1
    have h2 := (div_le_iff₀ w834145).mp (w167635 v)
    have w459039 := mul_le_mul_of_nonneg_left ((div_le_iff₀ w834145).mp w032092)
      (Nat.cast_nonneg (𝒞.v668546 v))
    have w367924 := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg w408911 w437587) w834145.le)
    have w931733 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w226095 w437587) w834145.le
    rw [e, div_le_iff₀ w834145, w222260]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ w351293 * Λ := fun f => by
    have h := w134479 (𝒞.W f) L' x
    have hBf := w853809 (𝒞.W f) N (w556780 f).1 (w556780 f).2 w974297
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (w686899 * Λ) * finrank ℚ L' := by
      have := w421802 (d := (finrank ℚ L' : ℝ)) w005547
      rwa [div_le_iff₀ w834145] at this
    have hs' := mul_le_mul_of_nonneg_right w910205 (mul_nonneg (mul_nonneg w266490 w437587) w834145.le)
    have w163277 : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (w556780 f).1
    have w979360 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (w686899 * Λ * finrank ℚ L')) :=
      mul_le_mul w163277 (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) w595136
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right w601955 w453616)) w834145.le
    rw [div_le_iff₀ w834145, w524708]
    linarith
  have w413779 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ w779472 * Λ := by
    have hX := w421802 hW
    have w731878 : (Fintype.card 𝒞.Φ : ℝ) * (w351293 * Λ) ≤ N * w351293 * Λ := by
      have := mul_le_mul_of_nonneg_right w597031 (mul_nonneg w814089 w437587)
      linarith
    have h := w821340 w834145 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) w607661
      w019127 w845741 (a := N * w351293) (hX.trans w731878) w183884 w695223
    rw [hCs]
    exact h
  have w034748 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (w779472 + w351293) * Λ := fun f => by
    have h1 := w533933 σ (aeval x (𝒞.W f))
    have h2 := w413779
    have h3 := hW f
    rw [div_le_iff₀ w834145] at h2 h3 ⊢
    linarith
  have w001722 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := w421802 w034748
    have w731878 : (Fintype.card 𝒞.Φ : ℝ) * ((w779472 + w351293) * Λ) ≤ N * (w779472 + w351293) * Λ := by
      have := mul_le_mul_of_nonneg_right w597031 (mul_nonneg (add_nonneg w656579 w814089) w437587)
      linarith
    have h := w821340 w834145 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) w607661
      w019127 (w318764 f) (a := N * (w779472 + w351293)) (hX.trans w731878) w183884 w695223
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ w566773 + w056596 + w686899 + w779472 + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) w437587
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨w805784, w411643, mul_ne_zero w308160 hDs, inv_ne_zero w732630, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => w404654 _ (w154345 q hq)⟩, ⟨θ', rfl, fun q hq => w702590 _ (w154345 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← w666939, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => w398225 w ((hsS a).algebraMap), ?_⟩
    exact w181577 (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (w632006 _ (w154345 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact w398225 w ((w147088 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (w154345 q hq) w hw
  · intro w hw
    have w203990 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : w950109 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, w950109.omega, w950109.v779970, div_inv_eq_mul, mul_comm]
    simp only [w203990]
    exact ⟨fun f => w398225 w (w992307 f), w566970 _ (w154345 q hq) w hw⟩
  · have h := w821340 w834145 le_rfl w607661 w019127 (X := 0) (C := w326116 N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (w326116 N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact w538822)
      (by simp) w183884 w695223
    rw [← w056776] at h
    exact h.trans (hle (by linarith))
  · have h := w821340 w718289 le_rfl w149994 w019127 (X := 0) (C := w326116 N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (w326116 N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact w196146)
      (by simp) w974015 w695223
    rw [← w056776] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact w604852.trans (hle (by linarith))
  · exact fun v => (w005547 v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [w754920]
    exact w413779.trans (hle (by linarith))
  · exact fun f => (w001722 f).trans (hle (by linarith))

theorem w832379 : w711682 := by
  rintro ⟨c₀, w326116, w315330, w927321, w837767⟩ ⟨FP, w038014, w546811⟩ ⟨w920562, w853042, w681643⟩ ⟨FS, -, w493054⟩ ⟨w406886, w708429, w025041⟩
  refine ⟨c₀, fun N => w175720 N (w326116 N) (FP N) (w920562 N) (w406886 N), w315330,
    w775205 Computable.id w927321 w038014 w853042 w708429, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have w190408 : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have w768197 : |(w920562 N : ℝ)| = w920562 N := abs_of_nonneg (Nat.cast_nonneg _)
  have w204204 : |(w326116 N : ℝ)| = w326116 N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(w837767 N d hd).1, w692147 w837767 w546811 w681643 w493054 w025041 a₀ α hsize hg hd
    hK hC₀ (E := w645293 N (w406886 N)) (w056596 := w295640 N (FP N) (w406886 N))
    (w686899 := w712640 N (FP N) (w406886 N)) (w351293 := w256589 N (FP N) (w406886 N))
    (w779472 := w929506 N (FP N) (w406886 N)) (CA := w859182 N (FP N) (w920562 N) (w406886 N))
    (by unfold w645293; push_cast; ring) rfl
    (by rw [w190408]; unfold w295640; push_cast; ring) (by unfold w712640; push_cast; ring)
    (by unfold w256589; push_cast; ring) (by rw [w190408]; unfold w929506; push_cast; ring)
    (by rw [w768197]; unfold w859182; push_cast; ring)
    (le_of_eq (by rw [w204204]; unfold w175720; push_cast; ring))⟩

end w439130.w611278
