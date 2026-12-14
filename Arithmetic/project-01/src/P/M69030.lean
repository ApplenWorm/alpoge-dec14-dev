module
public import P.M25119
public import P.M49094

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 w439130.w611278.w808686 Fintype
open scoped Nat

namespace w125629

variable {g M : ℕ}

private theorem w799702 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private theorem w759716 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (w799702 hG _))

private theorem w819350 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact w759716 hG k _

private theorem w063314 {G : ℕ → ℕ} (hG : w767388 G) {r a : ℕ} (h : r ≤ a) : r * a ≤ G a :=
  calc r * a ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem w761753 {G : ℕ → ℕ} (hG : w767388 G) {s n : ℕ} (h : s ≤ n) : s ^ n ≤ G n :=
  calc s ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem w960473 (a r : ℕ) : a ! ^ r ∣ (r * a)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem w899918 : card (w935068 g M) ≤ card (Frame g M) := by
  classical
  simp only [Frame, Fintype.card_fun, Fintype.card_option]
  exact Nat.le_self_pow (by omega) _

private theorem w956322 {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) (F : MvPolynomial σ ℤ) :
    aeval (fun l => Ideal.Quotient.mk I (X l)) F = Ideal.Quotient.mk I F := by
  have h : (aeval (fun l => Ideal.Quotient.mk I (X l)) : MvPolynomial σ ℤ →ₐ[ℤ] _) = Ideal.Quotient.mkₐ ℤ I :=
    MvPolynomial.algHom_ext fun l => by rw [aeval_X]; rfl
  exact DFunLike.congr_fun h F


end w125629

open w125629

public theorem w766939 : w125629 := by
  classical
  intro G G' hGG' hA hV g M s T R U hL hs hR hU
  have hG : w767388 G := hGG'.1
  obtain ⟨-, hM, h4, -, ht, -⟩ := id hL
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hsucc : ∀ i, G^[i + 1] s = G (G^[i] s) := fun i => Function.iterate_succ_apply' G i s
  have hle' : ∀ i ≤ 99, G^[i] s ≤ G' s := fun i hi => (w819350 hG hi s).trans (hGG'.2 s)
  have w378092 := hs.level
  set N := (G^[25] s)!
  have w595136 : 0 < N := Nat.factorial_pos _
  have hsG : s + 2 ≤ G^[25] s :=
    (w799702 hG s).trans (by simpa using w819350 hG (show 1 ≤ 25 by norm_num) s)
  have hN2 : 2 * T.N₀ ∣ N := by
    have h1 : 2 * T.N₀ ∣ s ! * 2 ! := by
      rw [mul_comm]
      exact mul_dvd_mul hs.w849280.2.2.2.2 (by simp [Nat.factorial])
    exact h1.trans ((Nat.factorial_mul_factorial_dvd_factorial_add s 2).trans (Nat.factorial_dvd_factorial hsG))
  have hN₀ : T.N₀ ∣ N := dvd_trans (dvd_mul_left _ _) hN2
  have w070265 : (G^[10] s)! ∣ N := Nat.factorial_dvd_factorial (w819350 hG (by norm_num) s)
  have w313178 : (G^[25] s)! ∣ N := dvd_rfl
  have w133564 : T.c ∣ N := Nat.dvd_factorial T.w444814 (hs.w849280.1.trans (by omega))
  have w387345 : ∀ k, w164717 (T.w613535 N k) (w907575 (g := g) M) :=
    fun k => w540488 hG hA hL hs w595136 w070265 k
  obtain ⟨σ, w180603, w274796, w936621⟩ := w130503 g
  choose B w181264 w143851 using fun k => T.w993717 w595136 hN2 k
  have B' := fun k => (T.w952974 w595136 hN2 k).some
  choose P w513159 hPc w403388 w022361 using fun k => (B k).w917917 hM h2
  choose P' w949116 w189507 w070624 w855790 using fun k => (B' k).w917917 hM h2
  have w480449 := fun k => T.w895776 hM h2 ht w595136 hN2 k (P' k) (w949116 k)
  let c₀ : w935068 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  let _ : LinearOrder (w935068 g M) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hsum : ∀ r : T.cone.w708171, ∃ (D : ℕ) (c : ℕ → T.cone.w708171),
      (∀ d, σ (algebraMap _ (w660187 g) (c d)) = 2 ^ d * algebraMap _ (w660187 g) (c d)) ∧
        r = ∑ d ∈ Finset.range D, c d := by
    intro r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨D, hD⟩ := w432286 T.cone.v668546 G
    refine ⟨D, fun d => T.cone.w353766 (weightedHomogeneousComponent T.cone.v668546 d G),
      fun d => T.w266816 w936621 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_⟩
    conv_lhs => rw [hD]
    exact map_sum _ _ _
  have w477261 : ∀ k, Ideal.span (Set.range fun a : T.cone.θ =>
      algebraMap T.cone.w708171 (T.w613535 N k) (T.cone.w353766 (X (.inl a)))) = ⊤ := by
    intro k
    refine eq_top_iff.2 ((B k).w741979 c₀ ▸ Ideal.span_mono ?_)
    rintro _ ⟨a, -, rfl⟩
    exact ⟨T.w693887.symm a, (w143851 k a).symm⟩
  let w : T.cone.θ ⊕ T.cone.η → T.cone.w708171 := fun l => T.cone.w353766 (X l)
  have w631577 : ∀ F, aeval w F = T.cone.w353766 F := w956322 T.cone.I
  have hw : Function.Surjective (aeval w : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] T.cone.w708171) :=
    fun r => by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨F, w631577 F⟩
  have w240261 : w786004 s (Sum.elim (fun l => algebraMap T.cone.w708171 (w660187 g) (w l))
      (w907575 (g := g) M)) := hs.sized
  have hκ : card (Fin T.r) ≤ s := by
    rw [Fintype.card_fin]
    exact hs.w849280.2.1
  have hH : ∀ k, v992012 s (T.ch k) := hs.w382262.2.2.1
  have w152520 : ∀ k, aeval w (T.ch k) ≠ 0 := fun k h =>
    T.w825449 k (Ideal.Quotient.eq_zero_iff_mem.1 ((w631577 _).symm.trans h))
  have w866059 : ∀ m k, T.v796865 m k = (m : T.cone.w708171) * aeval w (T.ch k) := fun m k => by
    rw [w631577]
    show Ideal.Quotient.mk T.cone.I (C (m : ℤ) * T.ch k) = _
    rw [map_mul, map_natCast C, map_natCast]
  have hD : ∀ k, T.v796865 N k = (N : T.cone.w708171) * aeval w (T.ch k) := w866059 N
  have w307406 := fun k => w073921 T.v598205 w hw (w907575 (g := g) M)
    (w558969 M) hG hA w240261 hκ T.ch hH w152520 w595136 w070265 (T.v796865 N) hD hV
    (fun k => (B k).w155231) w387345 k
  have w482465 : ∀ k, IsNoetherianRing (T.w613535 N k) := fun k => by
    have := T.w068829 w595136 k
    exact IsLocalization.isNoetherianRing (Submonoid.powers (T.v796865 N k)) _ inferInstance
  have w424751 := fun k m (hm : G^[20] s ≤ m) =>
    haveI := w482465 k
    w133229 (w558969 M) (B k).w155231 (w387345 k)
      fun B' _ _ => w307406 k B' 0 m hm
  have : IsDomain T.cone.w708171 := Function.Injective.isDomain _ T.v598205
  have hpos := w198188 T.v598205 c₀ (w558969 M c₀) (G^[20] s)
  have hr := fun k => (w159633 (y := w907575 (g := g) M) (m := G^[20] s)
    T.v598205 (T.v983474 w595136 k)).trans (Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)).symm
  have hcard : card (w935068 g M) ≤ s := w899918.trans (by omega)
  have hrank : Module.finrank T.cone.w708171 (w189907 T.cone.w708171 (w907575 (g := g) M) (G^[20] s)) - 1
      ≤ G' s := by
    have h1 := w923860 (B := T.cone.w708171) (w907575 (g := g) M) (G^[20] s)
    have h2 : card (w935068 g M) ^ G^[20] s ≤ G^[21] s := by
      rw [hsucc 20]
      exact (Nat.pow_le_pow_left hcard _).trans (w761753 hG (w759716 hG 20 s))
    have h3 := hle' 21 (by norm_num)
    omega
  have hwt : ∀ l, T.cone.v668546 l ≤ s := fun l => by
    cases l with
    | inl a =>
      show 1 ≤ s
      omega
    | inr y => exact hs.weight y
  have hgr : ∀ F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, aeval w F = 0 →
      ∀ d, aeval w (weightedHomogeneousComponent T.cone.v668546 d F) = 0 := fun F hF d => by
    rw [w631577] at hF ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.2 (T.cone.w582376 F (Ideal.Quotient.eq_zero_iff_mem.1 hF) d)
  have w739633 : G^[20] s + 2 ≤ G^[21] s := by
    rw [hsucc 20]
    exact w799702 hG _
  obtain ⟨L, d, V, l, w068228, hds, w245832, w965019, hls⟩ := w464809 T.v598205 w hw
    (w907575 (g := g) M) (w558969 M) hG hA w240261 hκ T.ch hH w152520 w595136 w313178 (T.v796865 N) hD
    T.cone.v668546 hwt hgr σ (fun l => T.w266816 w936621 (isWeightedHomogeneous_X ℤ T.cone.v668546 l)) (w180603 M)
    (t := Sum.inl) (fun _ => rfl) w477261 (G^[20] s + 2) w739633 (fun k => w424751 k (G^[20] s + 2) (by omega))
  have h21 : G^[20] s ≤ G^[21] s := w819350 hG (by norm_num) s
  choose w757149 w533442 w820042 w373821 using fun k => w032004 T.v598205 w hw
    (w907575 (g := g) M) (w558969 M) hG hA w240261 hκ T.ch hH w152520 w595136 w070265 (T.v796865 N) hD dvd_rfl k
    (by omega) hcard (P k) (P' k) (fun j f => by rw [w949116, w513159]) (by rw [w189507, hPc]) (by rw [w070624, w403388]) c₀ ((w480449 k).2 c₀)
    (w480449 k).1 (B' k).w155231 (fun _ w944744 => (B' k).w608036 hM c₀ w944744.ne_top) (w307406 k)
    (w424751 k _ le_rfl) (hr k) (l k) V w068228 (fun j γ => (w245832 j γ).1) (w965019 k) (hls k) fun E j β => by
      obtain ⟨C, e, m', hC, he, hm0, w424745, w214820⟩ := w648707 hG hA hL hs w595136 w070265 k (P k)
        (w513159 k) (hPc k) (w403388 k) c₀ (G^[20] s) h21 E j β
      refine ⟨C, e, m', hC, he, hm0, w424745, ?_⟩
      refine (congrArg (fun x : T.cone.w708171 => algebraMap T.cone.w708171 (w660187 g) x ^ e *
        (w907575 M c₀ ^ (G^[20] s + 2) * (P k).field E j (w383236 (w907575 (g := g) M) β /
          w907575 M c₀ ^ G^[20] s))) (w866059 m' k).symm).trans (w214820.trans (Finset.sum_congr rfl fun γ _ => ?_))
      exact congrArg (fun x : T.cone.w708171 => algebraMap T.cone.w708171 (w660187 g) x *
        w383236 (w907575 (g := g) M) γ) (w631577 (C γ)).symm
  have w923387 : ∏ k, w757149 k ∣ (G' s)! := by
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => w820042 k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (w960473 _ _).trans (Nat.factorial_dvd_factorial ?_)
    have h1 : T.r ≤ G^[60] s := hs.w849280.2.1.trans (w759716 hG 60 s)
    have h2 := hle' 61 (by norm_num)
    rw [hsucc 60] at h2
    exact (w063314 hG h1).trans h2
  let F : w558219 T.cone.w708171 (w660187 g) g :=
    { w069212 := w935068 g M
      w400530 := w935068 g M
      Open := Fin T.r
      w042895 := Fin L
      Frame := {f : T.cone.Φ // T.cone.W f ∉ T.cone.I}
      Member := w594081 g
      injective := T.v598205
      scale := σ
      exists_sum := hsum
      coord := w907575 M
      w867504 := w558969 M
      w262637 := w180603 M
      origin := c₀
      den := T.v796865 N
      den_ne_zero := T.v983474 w595136
      w034165 := fun k => ⟨4 ^ g, T.w266816 w936621 (by
        simpa using (isWeightedHomogeneous_C T.cone.v668546 (N : ℤ)).mul (T.w598866 k))⟩
      deriv := fun j => Derivation.w546409 (w895158 j) (T.w083971 j)
      w526046 := w024281 M
      volume := w375369 g T.c
      minor := fun E => T.cone.w353766 (T.D E)
      w719261 := 1
      w463037 := 2
      w804455 := w274796
      w186220 := fun e j => w936621 1 _ (w227598 M e j)
      w179812 := by
        rw [w375369, map_mul, map_natCast, w936621 2 _ w707411]
        ring
      w382116 := P
      w880853 := w513159
      w692627 := hPc
      w488174 := w403388
      w532347 := fun k E => by rw [w022361]; exact w181264 k E
      smooth := w387345
      faithful := fun k a => w126505.w770609 Subtype.val_injective (P k) (P' k)
        (fun j f => by rw [w949116, w513159]) a (w387345 k a) ((w480449 k).2 a)
      w582376 := fun k => (B k).w155231
      order := G^[20] s
      w018069 := w307406
      rank := Module.finrank T.cone.w708171 (w189907 T.cone.w708171 (w907575 (g := g) M) (G^[20] s)) - 1
      projective := fun k => w424751 k _ le_rfl
      finrank_eq := hr
      w011551 := fun j γ => T.cone.w353766 (V j γ)
      w341637 := d
      w120579 := fun j γ => T.w266816 w936621 (w245832 j γ).2
      form := l
      w581860 := fun k j γ => (w965019 k j γ).trans (congrArg _ (w631577 _))
      w232816 := hls
      w757149 := ∏ k, w757149 k
      independent := fun k A _ x hx => w373821 k A x fun h0 => hx (by
        rw [Nat.cast_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
      exists_point := fun k _ _ x => (B k).w780139 hM c₀ x
      frame := fun f i => T.cone.w353766 (X (.inl (T.w693887.symm (T.w322887 f.1 i))))
      jacobian := fun f => T.cone.w353766 (T.cone.W f.1)
      w552726 := w277345 g
      w674581 := fun f i => by
        have h := T.w266816 w936621 (isWeightedHomogeneous_X ℤ T.cone.v668546 (Sum.inl (T.w693887.symm (T.w322887 f.1 i))))
        rwa [show T.cone.v668546 (Sum.inl (T.w693887.symm (T.w322887 f.1 i))) = 1 from rfl, pow_one] at h
      w599597 := fun f => by
        have h := T.w266816 w936621 (T.cone.w945878 f.1)
        rwa [T.k₁_eq] at h
      w778950 := fun k => T.w678195 w595136 hN₀ k
      w802952 := fun k f => Classical.choice (T.w803696 w595136 hN₀ k f.2) }
  refine ⟨N, F, Subtype.val, hN₀, Nat.factorial_dvd_factorial (hle' 25 (by norm_num)), w923387, hrank,
    hds.trans (hle' 40 (by norm_num)), hcard, fun a => ⟨a, rfl⟩, ⟨{
      w131944 := Equiv.refl _
      den_eq := fun _ => rfl
      w461849 := Equiv.refl _
      w414413 := fun _ => rfl
      w945849 := Equiv.refl _
      w295366 := fun _ => rfl
      w688782 := fun f i => T.w693887.symm (T.w322887 f.1 i)
      frame_eq := fun _ _ => rfl
      w465943 := w936621
      w837574 := (Finset.prod_pos fun k _ => w533442 k : 0 < ∏ k, w757149 k)
      w527088 := rfl
      w546208 := rfl
      w153201 := rfl }⟩, rfl, fun _ => rfl, fun f i => ?_⟩
  obtain ⟨v, d, hfr, hch, hdiff, hcov, hri⟩ := w125629.w032810 T hM h2 w595136 hN2 w133564 hR U c₀ f.1 i
  exact ⟨v, d, hfr, hch, hdiff, hcov, hri⟩


end w439130.w611278.w960669
