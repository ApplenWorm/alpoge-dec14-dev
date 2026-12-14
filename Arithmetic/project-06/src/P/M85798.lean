import P.M49271
import P.M35996

noncomputable section
namespace w439130.w906888.w487073.w451509
open NumberField MvPolynomial Module
open w351061 (ht)
open w439130.V.w618655 (w767388 w126701 v383889 v992012 w536890 v750023)

private theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (hex : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hex
  exact ⟨H, hH, w586498 h hb, hz⟩

private theorem w197216 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : w439130.V.w618655.w899219 g x v) : w439130.V.w618655.w899219 g' x v := by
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
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim,
    fun _ => ⟨by simp [w369262], by simp [w369262]⟩⟩

private theorem w782675 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (w369262 σ).w588642 (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ w573381 _ => funext fun l => w573381 l (Finset.mem_univ l)⟩⟩

private theorem w499037 {G : ℕ → ℕ} (hG : w767388 G) {g k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g + 1] g) ≤ w126701 G g := by
  refine (hG.w907279 (k + 1) (i := g + 1) le_rfl).trans (hG.w519721 ?_)
  have h2 : (g + 1) + (g + 1) ≤ G^[2] g :=
    hG.v707039 (by rw [Function.iterate_one]; exact hG.v269580 g) (by rw [Function.iterate_one]; exact hG.v269580 g)
  have h3 : G^[2] g ≤ G^[99] g := hG.w324033 (by norm_num) le_rfl
  omega

private theorem w665726 {G : ℕ → ℕ} (hG : w767388 G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ w126701 G g :=
  hG.w519721 (by have := hG.w877084 99 g; omega)

theorem w719839 : w214198 := by
  intro w762939 G G' w513829 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := w513829.1
  have w596238 : ∀ b, w126701 G b ≤ G' b := fun b => by simpa using w513829.2 b
  have hmono := (w762939 F).2.1
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g + 1] g := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, v088870 (G (G^[k] E)) F ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (hmono _ _ ?_) hH
    rw [← Function.iterate_succ_apply' G k E, hE]
    exact (w499037 hG hk).trans (w596238 _)
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.w016201 k E
    have := hG.w877084 (g + 1) g
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : v750023 σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.v074912 (G^[i] g) →
      S.w588642 c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G^[i + 1] g) ∧
        S'.w588642 c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.w016201 i g
    have hd' : G^[i] g ≤ G^[k] E :=
      hE ▸ (hG.w324033 (by omega) le_rfl).trans (hG.w016201 k _)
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

end w439130.w906888.w487073.w451509
