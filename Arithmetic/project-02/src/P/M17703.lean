module
public import P.M11615

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w822190
variable {G : ℕ → ℕ}

theorem w161162 {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : w854558 2 y (y t) := by
  have w713276 : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : v992012 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (w721313 none).v121055 (w721313 (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, w713276, hb, ha⟩

theorem w306758 {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem w803655 {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : w854558 g w x) : w854558 g y (f x) := by
  obtain ⟨H, w152520, w954584, w387121⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    w152520 (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← w306758, w387121, map_zero]
  exact ⟨_, h1, w954584.rename _, h2⟩

theorem w319448 {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (w611074 : v992012 g μ) (w661051 : aeval (fun _ => θ) μ = 0) :
    w854558 g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (w306758 (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [w661051, map_zero])
  exact ⟨_, h1, w611074.rename _, h2⟩

theorem w904455 {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem v312080 (hG : w767388 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  w275913.w496146 hG g h

theorem w310582 (hG : w767388 G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem v708517 (hG : w767388 G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := w275913.w331226 hG g
  have w633919 : G g < G (G g) := w275913.w331226 hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := w310582 hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def w601558 (S : w192698) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem w551816 (S : w192698) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ w601558 S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem w174001 (hG : w767388 G) (S : w192698) {g : ℕ} {θ : S.k} (hL : S.G.w984725 g θ)
    (hr : S.r + 1 ≤ g) : (w601558 S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := w317307 (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : w601558 S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (v708517 hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem v340293 (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem w783194 (w947525 : v074912.v602443 G) (hG : w767388 G) (S : w192698) {g : ℕ} {θ : S.k} (hL : S.G.w984725 g θ)
    (hr : S.r + 1 ≤ g) (E : w198150) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : w854558 g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, w854558 (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, w854558 (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ w601558 S) :
    E.w889322 (G^[8] g) (w083519 S θ (w601558 S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      w854558 (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := w947525.w496484
  have w839725 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => v312080 hG g h
  have w504046 : g ≤ G^[4] g := le_trans (by omega) (w275913.w877084 hG g 4)
  have w451795 : ∀ d ∈ w601558 S, w854558 (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, w904455]
    have hw : ∀ o, w854558 (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono w504046
      · exact hX l
      · exact hY l
    have := (w947525.w129731 E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono w504046, w002415 _, by simp, by simp⟩
    rwa [v340293 (G := G)] at this
  have hinv : w854558 (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := v074912.w353828.v308409 hA (w451795 d₀ hd₀)
    rwa [v340293 (G := G)] at this
  have hcard : (w601558 S).card ≤ G^[3] g := w174001 hG S hL hr
  have w341115 : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := w310582 hG (G^[3] g)
    rwa [v340293 (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (w275913.w877084 hG g 3)
  refine ⟨⟨hτ.trans (w839725 (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (w839725 (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := w839725 (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (w451795 d₀ hd₀).mono (w839725 (by omega))
    · exact hθ.mono (w504046.trans (w839725 (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (w839725 (by omega))
      · exact (hY l).mono (w839725 (by omega))
    · have := v074912.w353828.v308409 hA (hY b')
      rw [v340293 (G := G)] at this
      exact this.mono (w839725 (by omega))
    · have := v074912.w353828.v308409 hA (hX b)
      rw [v340293 (G := G)] at this
      exact this.mono (w839725 (by omega))
    · have := (hA E (G^[6] g) _ _ ((w451795 d.1 d.2).mono (w839725 (by omega))) hinv).2.1
      rw [v340293 (G := G)] at this
      simp only [w083519, div_eq_mul_inv]
      exact this.mono (w839725 (by omega))

end w822190
end w387988.w430892
