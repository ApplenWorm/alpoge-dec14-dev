module

public import P.M93135
public import P.M88644
public import P.M35996

public section

namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  (w951798 σ σ g g' P 0).1 h hP

private theorem w069882 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

private theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : v992012 g P) : v992012 g (rename f P) :=
  (w951798 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem w480969 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g (-P) :=
  (w951798 σ σ g g P 0).2.2.2.2.1 hP

private theorem w248387 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g' Q) : v992012 (g + g') (P * Q) :=
  (w951798 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem w721313 {σ : Type} (l : σ) : v992012 1 (X l : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 0 0).2.2.1 l

private theorem w231464 {σ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def w626738 {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem w553557 {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (w573381 : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ w626738 i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [w626738, h, w573381]
  · simp [w626738, h]

theorem w266450 : w276543 := by
  intro G G' hGG' w437969 w912555 ι F _ _ _ g T i t x _ hti hx
  have w947525 := w174552 G hGG'.1
  have hlt : ∀ b, b < G b := w947525.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, w611074, w517617, w353163, w592289, -⟩ := w912555 _ F g w (t i) hti
  obtain ⟨ν, w671714, w713990, w911720, w935400, -⟩ := w912555 _ F g u x hx
  set a := ν.leadingCoeff
  have w147219 : w596923 (G g) (Polynomial.X - Polynomial.C (rename (w626738 i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using w480969 (w903527 (w626738 i ()) (w671714.2 ν.natDegree))
    · simpa using w002415 (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using w231464 (G g)
  obtain ⟨χ, e, w742592, w559464, w712017⟩ := w437969 (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (w626738 i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨w611074, w517617⟩) w147219 (Polynomial.monic_X_sub_C _)
  have w859501 : w157710 w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ w626738 i () = u :=
      w553557 () t _ rfl
    refine w712017 F w (fun _ => t i) _ (fun _ => w592289) ?_
    simp [w157710, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := w911720
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have w501435 : w673211 (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans w742592.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact w742592.2 _
    · simpa [Polynomial.coeff_zero_reverse, w559464] using pow_ne_zero e w353163
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 w859501
  obtain ⟨ρ, w833284, w457600, w598732, hρr, -⟩ := w912555 _ F (G (G g)) w _ w501435
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (w626738 i (0 : Fin 2))).toRingHom
  have w633919 : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have w061861 : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have w844297 : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt w713990 one_pos)
  have w513270 : w596923 (G (G (G g))) h := by
    refine ⟨w061861.trans (w671714.1.trans w633919), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using w002415 _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : v992012 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := w721313 _
      have hr := w903527 (w626738 i (0 : Fin 2)) (w671714.2 k)
      exact w586498 hle (w248387 hX hr)
  obtain ⟨χ', e', w206865, w392203, w571250⟩ := w437969 (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, w517617, w457600, w833284, w069882 w633919 w611074]) w513270 w844297
  have hxr : w157710 w x χ' = 0 := by
    refine w571250 F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, w592289, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ w626738 i (0 : Fin 2) = u :=
      w553557 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (w626738 i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := w935400
    rw [w157710, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [w157710, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', w069882 ?_ w206865, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (w947525.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [w392203, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero w353163 w598732)

end w439130.w250134.w618655
