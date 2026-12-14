module
public import P.M10469

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc
open Polynomial w357961 w357961.w560388.w846893 w439130.w966260.Core

theorem w844113 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (w294026 c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = w294026 c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem w983281 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem w671590 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem w901864 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    w294026 c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem w431525 : w338149 := by
  intro w336728 w912415 δ n
  obtain ⟨w929975, w970366⟩ := w336728 δ n
  refine ⟨w929975, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 w568087 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW w917482 w632393 w933058 hR1 w043364 w365541 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (w570199 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ w570199
  have hcomp : (w294026 c x).comp up = w294026 c x' := w844113 c x w570199
  have w724196 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (w294026 c x) t = w634623 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have w734784 : (w575919 𝒜 δ f).W = 𝒜.W.map up := rfl
  have w496633 : ∀ i, (w575919 𝒜 δ f).w646542 i = (𝒜.w646542 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have w056776 : ∀ i, (w575919 𝒜 δ f).w456816 i = (𝒜.w456816 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have w531544 : ∀ i, (w575919 𝒜 δ f).w476996 i = (𝒜.w476996 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have w099918 : ∀ j, (w575919 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have w642460 : (w575919 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have w252782 : w294026 c x (w575919 𝒜 δ f).D = w294026 c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have w655147 : w294026 c x (w575919 𝒜 δ f).β = x (w238639 f (.inr (.inr 1))) := w901864 c x _
  have hunit : IsUnit (w294026 c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨w575570, w855425, w909839, w737065⟩ := (w632393 (WittVector p Ω) (w294026 c x)).1 hunit
  have w938349 : IsUnit (w294026 c x' 𝒜.D) := w252782 ▸ w575570
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := w912415 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have w627810 : ((w575919 𝒜 δ f).W.map (w294026 c x)).Monic := by
    rw [w734784]
    exact (𝒜.monic.1.map up).map _
  have w246414 : ∀ i, (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).Monic := by
    intro i
    rw [w496633]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, w485079⟩ := roots _ w627810 w909839
  choose ρ hρ w550054 using fun i => roots _ (w246414 i) (w737065 i)
  have w862310 : ((w575919 𝒜 δ f).W.map (w294026 c x)).natDegree = 𝒜.W.natDegree := by
    rw [w734784, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have w222758 : ∀ i, (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).natDegree = (𝒜.w646542 (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [w496633, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((w575919 𝒜 δ f).W.map (w294026 c x)).natDegree) := ⟨⟨0, by rw [w862310]; exact hW⟩⟩
  have w164382 : ∀ a, w634623 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((w575919 𝒜 δ f).W.map (w294026 c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, w734784, w724196] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((w575919 𝒜 δ f).w456816 i).eval₂ (w294026 c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).eval (((w575919 𝒜 δ f).w456816 i).eval₂ (w294026 c x) (Θ a)) = 0 := by
      rw [eval_map, w496633, w056776, w724196, w724196]
      exact (w933058 (WittVector p Ω) x' (Θ a) w938349 (w164382 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (w575919 𝒜 δ f).w565168 (w294026 c x) (Fin ((w575919 𝒜 δ f).W.map (w294026 c x)).natDegree)
      (fun i => Fin (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨w485079, w550054⟩, w883369 := ⟨hΘ, hρ⟩, w456816 := hs }
  obtain ⟨T, r', w318535, w112801, hr', hrange⟩ := ((w632393 (WittVector p Ω) (w294026 c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, w757740, w874779, w270907, w553500⟩ := w318535
  have w227885 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have w694793 : T.w382262 ⊆ Set.range r := by
    rw [← w227885, hrange]
  have w774270 : T.vp.coeff 0 ≠ 0 := by
    rw [w757740]
    exact w983281 w855425
  have hcard : ∀ i, Fintype.card (Fin (((w575919 𝒜 δ f).w646542 i).map (w294026 c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, w222758]
    exact w917482 i
  have w137697 : ∀ a, ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (w080701.w702044 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine w365541 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (w671590 w938349) (fun j _ => by rw [w164382 a]) ?_ ?_ ?_
    · intro j
      have h := (w553500 a).2.2 j
      rw [w252782, w099918, w724196] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : w294026 c x' 𝒜.D * T.z i (T.s i a) =
          w634623 c x' (w634623 c x' (Θ a) (𝒜.w456816 (f.getD 𝒜.inf) i)) (𝒜.w476996 (f.getD 𝒜.inf) i) := by
        have h := (w270907 i (T.s i a)).2.2
        rw [w252782] at h
        rw [h, hTs]
        show ((w575919 𝒜 δ f).w476996 i).eval₂ (w294026 c x) (ρ i (s i a)) = _
        rw [← hs i a, w531544, w056776, w724196, w724196]
      exact fun j _ => by rw [e]
    · have h := (w553500 a).2.1
      rw [w252782, w642460, w724196] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := w970366 p (w080701.w702044 p) Ω w568087 k η ζ _ (Fin M) _ T r
    (ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀) R hn hcard w112801 w774270 w694793 hR1 w043364 w137697
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, w874779, w655147]
  rfl

end w439130.w966260.Loc
