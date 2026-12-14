import P.M86021
import P.M44305
import P.M76325
import P.M84981

set_option autoImplicit false
noncomputable section
namespace w837530.w801339
attribute [local irreducible] w299695.E w299695.w731930
open Matrix w581521 w581521.L w175273 w175273.S w175273.w675311
open w810138 (w467740 w217070 w478944 v886128 w006465)
open w228282 (co w457624 w419489)
open w299695 (E w938564 w633640)
open w399838 (w265480 w733626)
open w399838.B (w594461 w434890 w623087)

def w338608 : Prop := w399838.B.w189009 fun D g _ c R => w434890 g R → ∀ τ, w399838.B.w925012 c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : w810138.w467740 g,
  w217070 (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = w810138.v089970 δ.1 (τ x) → ∃ γ ∈ D.w499190 M, w594461 τ γ δ
theorem mono {F G : ℕ → ℕ} (h : w806324 F) (l : ∀ R, F R ≤ G R) : w806324 G := fun n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v d =>
  (h n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s k f p p' b v ((Nat.factorial_dvd_factorial (l R)).trans d)).imp fun _ o =>
    ⟨o.1, ⟨o.2.1.1, o.2.1.2.imp fun _ t => ⟨t.1.trans (l _), t.2⟩⟩, o.2.2⟩
theorem w296240 (a : w481439) (x : w037870) (pt : w174642.w188430) (w283160 : w228282.w018871.w384032) (w113447 : w056784.w638137) (w085240 : w399838.K.w061500) (w026007 : w399838.B.w962713) (w001567 : w399838.B.w660895)
    (mul : w399838.B.w512818) (sp : w338608) {F : ℕ → ℕ} (w983202 : w265480 F) (gp : w975890 F) : w806324 (w733626 F) := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R w302158 cs w384715 q0 w087246 w925231 ⟨M0, _⟩ w269440
  have sd := w302158.2.2.1.1
  have b : w299695.w524132 R := sd.1
  have b' : w299695.w524132 (R + M) := b.mono (Nat.le_add_right _ _)
  have i0 : ∀ k R, R ≤ F^[k] R := fun k R => w805401 w983202 (Nat.zero_le k) R
  have w528889 : 65536 ≤ F R := b.trans (i0 1 R)
  obtain ⟨L, hL⟩ : ∃ L, (F R).factorial = L := ⟨_, rfl⟩
  have w763331 : 0 < L := hL ▸ Nat.factorial_pos _
  have w656176 : ∀ G ≤ g + g', ∀ M, 0 < M → L ∣ M → w056784.w209881 G M (E 95 M) := fun G l M o d => w113447 G M ⟨o, .trans (hL ▸
    Nat.factorial_dvd_factorial ((w299695.w689939 6 (w938564 b (.add (.v558824 l (.add (.v570375 (le_of_add_le_left w302158.2.1)) (.v570375 cs.1))) .v952775))).trans
      ((w299695.w579519 6 1 R).trans_le (w029068 (m := 0) w983202 b le_rfl)))) d⟩
  have w575353 : R + 1 ≤ L := (w576097 w983202 R).trans_le (hL ▸ Nat.self_le_factorial _)
  have r1 : R + 1 ≤ E 95 L := w575353.trans (w633640 _ _)
  have r2 : E 95 L ≤ F^[3] R := w029068 w983202 (b.trans (le_of_lt w575353)) ((hL ▸ w938564 w528889 (.v576702 (.v570375 le_rfl))).trans (w029068 (m := 1) w983202 w528889 le_rfl))
  have n1 : w623087 B.D (E 95 L) := w399838.B.w623087.mono ⟨b.mono (Nat.le_succ R), ⟨sd.2.1.1.trans (Nat.le_succ R), fun i j k =>
    (sd.2.1.2 i j k).trans (Nat.cast_le.2 (Nat.le_succ R))⟩, _, w964983.P.w350410, fun i => by
      obtain ⟨P, p1, p2, w042049, w182631⟩ := sd.2.2 (i, ())
      exact ((Complex.norm_real _).ge.trans (w085240 R _ ⟨P, p1, p2, w042049, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ P).trans
        ((congrArg _ w182631).trans (map_zero _))⟩).1).trans_eq (Nat.cast_succ R).symm⟩ r1
  have c1 := w399838.B.w224898 cs (le_of_lt r1)
  have w586492 := w656176 g' (Nat.le_add_left _ _) L w763331 dvd_rfl
  have w293067 : ∀ R', E 95 L ≤ R' → w434890 g' R' := fun R' l => ⟨_, w586492.good.red.1, by
    rw [one_div, inv_inv]; exact_mod_cast w586492.pure.1.1.red.2.2.trans l, w586492.good.red.2⟩
  obtain ⟨w488775, w747348, w321856⟩ := w026007 B.D g' m c _ n1 c1 q τ q0 w925231 w384715
  obtain ⟨N, w314287, w966260, sp⟩ := sp B.D g' m c _ n1 c1 (w293067 _ le_rfl) τ w384715
  have w810668 := b.mono (i0 4 R)
  replace w269440 : N * L ∣ M := ((Nat.mul_dvd_mul (Nat.dvd_factorial w314287 (w966260.trans (w029068 w983202 n1.1 r2))) hL.symm.dvd).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ((w938564 w810668 (.add (.v570375 le_rfl)
      (.v570375 (w805401 w983202 (m := 1) (by norm_num) R)))).trans ((w029068 w983202 w810668 le_rfl).trans (w805401 w983202 (by norm_num) R)))))).trans w269440
  have w444354 : L ∣ M := dvd_of_mul_left_dvd w269440
  have w166225 : 3 ∣ L := hL ▸ Nat.dvd_factorial three_pos (le_trans (by norm_num) w528889)
  have G' := (w656176 g' (Nat.le_add_left _ _) M M0 w444354).good
  have m0 := a.b.w860498 g r L _ _ (w656176 g (Nat.le_add_right _ _) L w763331 dvd_rfl).good
  have m1 := a.b.w860498 g r M _ _ (w656176 g (Nat.le_add_right _ _) M M0 w444354).good
  have fx : ∀ v : w295602 B.D.n ℝ, W.w093127 1 *ᵥ v = v := fun v => by rw [show W.w093127 1 = 1 from w581521.L.w261683, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (w473129 B.D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ w006465 g' M, w594461 τ γ δ :=
    ⟨(w926680.R.w682678 w321856 1 ⊓ (w006465 g' M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  replace sp : ∀ δ ∈ w006465 g' M, ∀ x ∈ B.D.X, ∀ x' ∈ B.D.X, τ x' = w810138.v089970 δ.1 (τ x) → ∃ γ ∈ B.D.w499190 L, w594461 τ γ δ :=
    fun δ d x hx x' hx' e => by
      have w269440 : ((N * L : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (w269440.mul_left 2)
      obtain k | k := G'.base.w602365 δ d
      · exact sp L w763331 w166225 δ (fun i j => w269440.trans (k i j)) x hx x' hx' e
      have w571971 := fun x hx => v805736.Top.w573010 w810138.w465531 δ (w384715 x hx).1.1
      obtain ⟨γ, o, t⟩ := sp L w763331 w166225 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => w269440.trans (by
        rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (w571971 x hx).symm)
      exact ⟨γ, o, t.1, fun x hx => (t.2 x hx).trans (w571971 x hx)⟩
  have w773159 : F^[4] R ≤ F^[4] (R + M) := w983202.mono.iterate 4 (Nat.le_add_right _ _)
  have w126696 := (r2.trans (w805401 w983202 (n := 4) (by norm_num) R)).trans w773159
  have w674330 := w001567 B.D g' _ τ w488775 q (2 * M ^ 2) _ Λ (n1.mono w126696) w321856 (w293067 _ w126696) (c1.1.trans w126696) ((w747348.trans (w029068 w983202 n1.1 r2)).trans w773159)
    (w087246.trans ((le_of_lt r1).trans w126696)) (by positivity) ((w938564 b' (.mul .v952775 (.pow (.v570375 (Nat.le_add_left _ _)) .v952775))).trans
      (w029068 w983202 b' (i0 3 _))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => w926680.R.v905798 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, (mul g' M _ G'.w441847).2 δ k, t⟩
  obtain ⟨Γ₀, g1, -⟩ := gp n D μ₀ h₀ g r B 𝔲 e R w302158 L w763331 hL.dvd
  obtain ⟨Γ₁, g2, w399631⟩ := gp n D μ₀ h₀ g r B 𝔲 e R w302158 M M0 (hL.dvd.trans w444354)
  obtain ⟨w514551, T, t1, t2⟩ := v498322 e a x.lv m1 g2 w399631 w674330
  have w623347 := b'.mono (i0 5 _)
  refine ⟨w141995 e M Λ, ⟨⟨w514551, T, T.finite_toSet, t2⟩, fun γ ⟨β, s, δ, d, k⟩ => let ⟨δ', d1, d2⟩ := (hΛ δ).1 d; ⟨β, s, δ, δ', d1, d2, k⟩⟩,
    ⟨w514551, T, (t1.trans (w938564 w623347 (.mul (.v570375 (w805401 w983202 (m := 1) (by norm_num) _)) (.v570375 (w029068 w983202 (n1.1.mono w126696) le_rfl))))).trans
      ((w029068 w983202 w623347 le_rfl).trans (w805401 w983202 (n := 99) (by norm_num) _)), t2⟩,
    v182749 e a w384715 pt (a.b.w860498 _ _ M _ _ (w656176 _ le_rfl M M0 w444354).good) h₀ (fun γ ⟨β, s, δ, d, k⟩ μ h =>
      w738304 (R := ℂ) γ ▸ (k.w754151 a ((m1.mem β).1 s).1 (w674330.1 δ d) h).1) fun μ h μ' h' => ?_⟩
  obtain ⟨⟨x1, w838305⟩, -⟩ := w023841 e h
  obtain ⟨⟨w223984, y2⟩, -⟩ := w023841 e h'
  refine (v024928 a m1 G'.w441847 x1 w223984 (w384715 _ w838305).1.1 (w384715 _ y2).1.1).trans ⟨fun ⟨p, p'⟩ => ?_, ?_⟩
  · obtain ⟨β, s, w⟩ := m1.sep _ x1 _ w223984 p
    obtain ⟨δ', d1, d2⟩ := G'.base.sep _ (w384715 _ w838305).1.1 _ (w384715 _ y2).1.1 p'
    obtain ⟨δ, d3, w485701⟩ := sp δ' d1 _ w838305 _ y2 d2
    have w531433 : (e.σ μ').2 = v089970 δ (e.σ μ).2 := w174642.B.w785766 c ((w384715 _ y2).2.symm.trans ((congrArg _ (d2.trans (w485701.2 _ w838305).symm)).trans
      (w384715 _ ((w926680.R.v905798 w485701.1).2.le ⟨_, w838305, rfl⟩)).2))
    have s0 := w721007 w283160 M0 w444354 s
    obtain ⟨γ, o, k⟩ := w656128.1 ((g1.2.2 μ h μ' h').1.1 ⟨β, s0, δ, d3, _, rfl, Prod.ext w w531433⟩)
    obtain ⟨β', s', δ₁, w644158, R'⟩ := g1.2.1 γ o
    have w530770 : ∀ {β}, β ∈ w457624 g r L → w419489 β := fun h => ((m0.mem _).1 h).1
    obtain ⟨w933416, w624631⟩ := ((x.lv _ L).1 _).1 w644158
    have v := (v667774.w754151 a (w530770 s') w933416 (γ := w430843 γ) R' h).2
    rw [w738304, ← k] at v
    have mm := mul_mem (inv_mem s0) s'
    have e1 := w774972 a (w530770 mm) (w121311 e a m0 (hL ▸ Nat.dvd_factorial two_pos (le_trans (by norm_num) w528889)) mm) x1 (by
      rw [(w598952 a).w939312 (w530770 s') (w530770 (inv_mem s0)) x1, show w810138.v089970 β'.1 _ = _ from (congrArg Prod.fst v).trans w,
        ← (w598952 a).w939312 (w530770 s0) (w530770 (inv_mem s0)) x1, inv_mul_cancel, w228282.v834731])
    have e2 := w240050.w707307.v456095 x.c2 (mul_mem (inv_mem w485701.1) (((x.lv _ 3).1 _).2 ⟨w933416, fun i j =>
      (Int.natCast_dvd_natCast.2 w166225).trans (w624631 i j)⟩)) w838305 (by
        rw [v089970, show Matrix.map _ _ = _ from w283727 _ _, ← mulVec_mulVec,
          show w581521.L.w656176 ℝ δ₁ *ᵥ _ = w581521.L.w656176 ℝ δ *ᵥ _ from (congrArg Prod.snd v).trans w531433, mulVec_mulVec, (w619373 δ).2, one_mulVec])
    rw [← inv_mul_eq_one.1 e1, ← inv_mul_eq_one.1 e2] at R'
    exact ⟨γ, ⟨β, s, δ, (hΛ δ).2 ⟨δ', d1, w485701⟩, R'⟩, k⟩
  · rintro ⟨γ, ⟨β, s, δ, d, R'⟩, k⟩
    obtain ⟨δ', d1, d2⟩ := (hΛ δ).1 d
    have v := (R'.w754151 a ((m1.mem β).1 s).1 (w674330.1 δ d) h).2
    rw [w738304, ← k] at v
    rw [← v]
    exact ⟨((m1.mem β).1 s).2 _ x1, d2.2 _ w838305 ▸ ((a.G.f.w524808 g' M _ G'.w441847).1 δ').1 d1 _ (w384715 _ w838305).1.1⟩
end w837530.w801339
