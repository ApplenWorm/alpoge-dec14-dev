module
public import P.M70309
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v633830
open w351061 NumberField MvPolynomial Module

private theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w197216 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : w899219 g x v) : w899219 g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def w369262 (σ : Type) [Fintype σ] : v750023 σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem w723029 (σ : Type) [Fintype σ] (g : ℕ) : (w369262 σ).v074912 g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim, fun _ => ⟨by simp [w369262], by simp [w369262]⟩⟩

private theorem w782675 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (w369262 σ).w588642 (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩⟩

private theorem w223658 {G : ℕ → ℕ} (hG : w767388 G) {g d k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g] g + d) ≤ w126701 G (g + d) := by
  have h1 : G^[g] g + d ≤ G^[g + 1] (g + d) :=
    hG.v707039 (hG.w324033 le_rfl (Nat.le_add_right g d)) ((Nat.le_add_left d g).trans (hG.w016201 g _))
  refine (hG.w907279 (k + 1) h1).trans (hG.w519721 ?_)
  have h2 : (g + d + 1) + (g + d + 1) ≤ G^[2] (g + d) :=
    hG.v707039 (by rw [Function.iterate_one]; exact hG.v269580 (g + d))
      (by rw [Function.iterate_one]; exact hG.v269580 (g + d))
  have h3 : G^[2] (g + d) ≤ G^[99] (g + d) := hG.w324033 (by norm_num) le_rfl
  omega

private theorem w665726 {G : ℕ → ℕ} (hG : w767388 G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ w126701 G g :=
  hG.w519721 (by have := hG.w877084 99 g; omega)

theorem w719839 : w214198 := by
  intro G G' w513829 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := w513829.1
  have w596238 : ∀ b, w126701 G b ≤ G' b := fun b => by simpa using w513829.2 b
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h1
    linarith
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g] g + finrank ℚ F := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, (G (G^[k] E) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hD) hH
    have : G (G^[k] E) ≤ G' (g + finrank ℚ F) := by
      rw [← Function.iterate_succ_apply' G k E, hE]; exact (w223658 hG hk).trans (w596238 _)
    exact_mod_cast this
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.w016201 k E
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : v750023 σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.v074912 (G^[i] g) →
      S.w588642 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G^[i + 1] g) ∧
        S'.w588642 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.w016201 i g
    have hd' : G^[i] g + finrank ℚ F ≤ G^[k] E :=
      hE ▸ (Nat.add_le_add_right (hG.w324033 (by omega) le_rfl) _).trans (hG.w016201 k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => w586498 hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (w197216 hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : v750023 σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.v074912 (G^[i] g) → S.w588642 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk w404670 hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact w211533 (hG.w324033 (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk w630199 hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', w843462, hlt⟩
      · exact w211533 (hG.w324033 (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have w713276 := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (w843462 j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (w369262 σ) (fun j => j.elim) hσ (by simp [w369262])
    (by simpa [w369262] using hσ) (w723029 σ _) (w782675 _) (fun j => j.elim)
  exact w211533 ((w665726 hG le_rfl).trans (w596238 g)) h0

end w439130.V.w618655.v633830
