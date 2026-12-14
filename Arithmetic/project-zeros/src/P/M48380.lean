module

public import P.M91343
public import P.M22792
import P.M25890
import P.M07709
import P.M03669
import P.M74439
import P.M77004

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701 w731463

variable {w : w178017} {sc : w816080} {g : w566519} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → v088177 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc (q α) (S α).w321324} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem w599624 (ST : w621322 w sc g S hi q J P s cS)
    (w473158 : ∀ α, (S α).w098372 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (w994217 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, w131897 → ZMod (ST.w166199 α)) (w249891 : ∀ α, w131897 → ZMod (ST.D α * ST.h ^ 2)),
      w369767 (fun ω α => (U α ω, w249891 α ω)) →
      dist ((w.A.pl P).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal) U ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891))
        ((w.A.pl P).v885041 (w.w664843 ST.w173335 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (w249891 α ω).val : ℕ) : ZMod (ST.w166199 α))) ⊞₂
          w.w664843 ST.w121925 (fun α => (s α).toNNReal) w249891)) ≤ η)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (X : w131897 → ∀ α, ZMod (q α)) (Rx : w131897 → ∀ α, Fin (v α))
    (G : w131897 → ST.w673210) (hU : w369767 (v908891 (v908891 X Rx) G)) :
    ∃ (Y₀ : w131897 → ∀ α, ZMod (ST.D α)) (X'' : w131897 → ∀ α, ZMod (q α)),
      w369767 (v908891 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      ∑ α, s α * (w081091 sc.n (S α).w321324 (w775606 g (S α) (hi α) (s α) P (s α) 0) -
            w604244 sc.n (w775606 g (S α) (hi α) (s α) P (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.w454187.e + w067262 ST) +
            400 * ST.w454187.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.w454187.e + 20 * w067262 ST)) -
          Fintype.card σ * (70 * ST.w454187.e + 40 * w067262 ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.A.pl P).b (w.v377735 J fun α ω => X ω α)
          ((w.A.pl P).v885041 (w392675 w.A.tow058570 (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            w733106 ST s₀ G)) := by
  classical
  have hI : w595660 w.A := fun ℓ x x' hx hx' => w153343 w.exact ℓ hx hx'
  let U : w131897 → ∀ α, ZMod (ST.w166199 α) := fun ω => (G ω).1
  let V₀ : w131897 → ∀ _ : σ, ZMod (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : w131897 → ∀ _ : σ, ZMod ST.h := fun ω => (G ω).2.2.1
  let L : w131897 → ∀ α, ZMod (ST.D α) := fun ω => (G ω).2.2.2
  have hG : v908891 U (v908891 V₀ (v908891 H L)) = G := rfl
  have hU' : w369767 (v908891 (v908891 X Rx) (v908891 U (v908891 V₀ (v908891 H L)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, w291978, w677075, w085552, w496698, w626395, w121118, w503594, w160421, w008238, w504167, w372342, w485397, w943716⟩ :=
    w643468 q ST.w166199 (fun _ => ST.h) ST.D v P X Rx U V₀ H L hU'
  refine ⟨Y₀, w008047 q ST.w166199 (fun _ => ST.h) ST.D P
    (w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀)) U V₀, ?_, w503594, ?_⟩
  · rw [← hG]; exact w160421
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let Z := w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀)
    let w249891 := w180815 (fun _ => ST.h) ST.D V₀ Y₀
    let W := w205727 (fun _ => ST.h) ST.D H L Y₀
    let w647341 : ∀ α, w131897 → ZMod (ST.w166199 α) := fun α ω => U ω α - ((P * (w249891 ω α).val : ℕ) : ZMod (ST.w166199 α))
    let w094317 := w.w664843 ST.w173335 s' (fun α ω => U ω α)
    let e₀ := w.w664843 ST.w173335 s' w647341
    let w734382 := w.w664843 ST.w121925 s' (fun α ω => w249891 ω α)
    let w702171 := w.w664843 ST.w121925 s' (fun α ω => w359468 (fun _ => ST.h) ST.D w249891 W ω α)
    let w554117 := w.w664843 ST.w121925 s' (fun α ω => w029214 ST V₀ H L ω α)
    let κ : (∀ α, ZMod (ST.w166199 α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) → (∀ α, ZMod (q α)) :=
      fun uy α => (((uy.1 α).val : ℕ) : ZMod (q α)) - ((P * (uy.2 α).val : ℕ) : ZMod (q α))
    let κ' : ST.w673210 → (∀ α, ZMod (q α)) :=
      fun gg α => (((gg.1 α).val : ℕ) : ZMod (q α)) - ((P * ST.D α * (gg.2.1 α).val : ℕ) : ZMod (q α))
    let m : (w131897 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w392675 w.A.tow058570 (fun α ω => E ω α) s'
    let w672854 : (w131897 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.v377735 J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, w249891 ω)) = X := by
      funext ω α
      have := w121118 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; ring
    have w683248 : ∀ X' : ∀ α, w131897 → ZMod (q α), w.v377735 J X' = w.w664843 J (fun _ => 1) X' := fun X' => by
      simp only [w178017.v377735, w178017.w664843, one_smul]
    have w913280 : Eqv w672854 := by
      intro g E hE
      simp only [w672854, w683248]
      exact w.w280064 J _ g E hE
    have w608411 : ∀ E, w369767 E → (w672854 E).v463997 = 0 := fun E hE => by
      simp only [w672854, w683248]
      exact w.w924028 J _ hE
    have w730673 : w369767 G := w063112.w949131 hU
    have hX : w369767 X := w063112.w812984 (w063112.w812984 hU)
    have w979880 : w369767 U := by
      have h' : w369767 (v908891 U (v908891 V₀ (v908891 H L))) := by rw [hG]; exact w730673
      exact w063112.w812984 h'
    have w805602 : w369767 w249891 := w063112.w812984 (w063112.w949131 (w063112.w949131 w677075))
    have w458156 : w369767 (w359468 (fun _ => ST.h) ST.D w249891 W) := by
      rw [← w943716]; exact w805602.w205776 w008238
    have w679150 : ∀ α, Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
    obtain ⟨hn1, hn2, hn3, w520164, w748074⟩ := w915330 ST w679150
    obtain ⟨w638030, w743037, w121899, w655264, w234354⟩ := w494284 ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨w693745, w454424⟩ := w842025 ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨w059028, w440030⟩ := w336579 ST X Rx U V₀ H L Y₀ hv1 w008238 w504167 w372342 w485397 w943716
    have w700804 : w369767 (fun ω α => w647341 α ω) := w743037
    have w261596 : w369767 (w029214 ST V₀ H L) := w693745
    have w753579 : w369767 (v908891 Z (v908891 G Y₀)) := by rw [← hG]; exact w291978
    have hZU : w369767 (v908891 Z (v908891 U (v908891 w249891 W))) := w677075
    have w983949 : w704569 U G := by rw [← hG]; exact w085552
    have w082042 : w704569 w249891 (v908891 G Y₀) := by rw [← hG]; exact w496698
    have hW : w704569 W (v908891 G Y₀) := by rw [← hG]; exact w626395
    have heU : v050344 U w094317 := w.w571911 ST.w173335 s' w979880
    have he₀ : v050344 (v908891 U w249891) e₀ := by
      refine (w.w571911 ST.w173335 s' w700804).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : w249891 ω = w249891 ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [w647341, h1, h2]
    have w377239 : v050344 w249891 w734382 := w.w571911 ST.w121925 s' w805602
    have w939756 : v050344 (v908891 w249891 W) w702171 := by
      refine (w.w571911 ST.w121925 s' w458156).mono ?_
      intro ω ω' h
      have h1 : w249891 ω = w249891 ω' := (Prod.ext_iff.1 h).1
      have h2 : W ω = W ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [w359468, h1, h2]
    have w621978 : v050344 G w554117 := by
      refine (w.w571911 ST.w121925 s' w261596).mono ?_
      intro ω ω' h
      funext α
      simp only [w029214, V₀, H, L, h]
    have w866957 : w094317.v463997 = 0 := w.w924028 ST.w173335 s' w979880
    have w848723 : e₀.v463997 = 0 := w.w924028 ST.w173335 s' w700804
    have w821633 : w734382.v463997 = 0 := w.w924028 ST.w121925 s' w805602
    have w102964 : w702171.v463997 = 0 := w.w924028 ST.w121925 s' w458156
    have w203293 : w554117.v463997 = 0 := w.w924028 ST.w121925 s' w261596
    have w789497 : w008238 • w734382 = w702171 := by
      have := w.w280064 ST.w121925 s' w008238 w249891 w805602
      exact this.trans (by rw [w943716])
    have w018422 : dist ((w.A.pl P).v885041 (w094317 ⊞₂ w734382)) ((w.A.pl P).v885041 (e₀ ⊞₂ w734382)) ≤ η := by
      have w141788 : w369767 (v908891 U (v908891 w249891 W)) := w063112.w949131 w677075
      obtain ⟨w721042, hYW, w987676⟩ := w250976.1 w141788
      obtain ⟨w722820, -, -⟩ := w250976.1 hYW
      have hUY : w369767 (v908891 U w249891) :=
        w250976.2 ⟨w721042, w722820, w987676.mono (w063112.w656511 U) (w063112.w918754 w249891 W)⟩
      let e : (∀ α, ZMod (ST.w166199 α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) ≃
          ∀ α, ZMod (ST.w166199 α) × ZMod (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => w249891 ω α) (w063112.w523873 hUY e)
    have w437305 : (∑ α, s α * w081091 sc.n (S α).w321324 (w775606 g (S α) (hi α) (s α) P (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.w454187.e + w067262 ST))) ≤
        w530770 (w672854 fun ω => Z ω + κ (U ω, w249891 ω)) ((e₀ ⊞₂ w734382) ⊞₂ m Z) := by
      have hpg := w.w244874 ST.w196975 ST.w173335 ST.w121925 hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) w647341
        (fun α ω => w249891 ω α) w638030 w121899 w655264 hn1 w234354
      have e2 : w672854 (fun ω => Z ω + κ (U ω, w249891 ω)) = w.v377735 ST.w196975 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [w672854, w178017.v377735, ST.w524077]
      rw [e2]
      have hn : ST.w454187.n = sc.n := ST.w491744.2.1
      have hT : ST.w454187.T = 2 * sc.T := ST.w491744.2.2.2.2
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.w751549.le (by linarith [sc.w487912])).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * w081091 ST.w454187.n (S α).w321324
            (w775606 g (S α) (hi α) (s α) P (s α) 0) =
          ∑ α, s α * w081091 sc.n (S α).w321324 (w775606 g (S α) (hi α) (s α) P (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [w067262]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (w672854 (w205776 w008238 fun ω => Z ω + κ (U ω, w249891 ω)) ⊞₂ w851296 w.A.tow058570 W)
        (w672854 (fun ω => Z ω + κ (U ω, w249891 ω)) ⊞₂ w851296 w.A.tow058570 W) ≤
        Fintype.card σ * (70 * ST.w454187.e + 40 * w067262 ST) := by
      have w244651 : ∀ α, w369767 (fun ω => w205776 w008238 X ω α) := (w834876.1 (hX.w205776 w008238)).1
      have hps := w.w847589 ST.w196975 (fun α ω => X ω α) (fun α ω => w205776 w008238 X ω α) (fun α ω => W ω α) w520164 w059028
        w244651 (fun α d => -((P : ℤ) * (d.val : ℤ))) hn1 w748074 (fun α => (w440030 α).trans hn2)
      have e1 : w672854 (w205776 w008238 fun ω => Z ω + κ (U ω, w249891 ω)) = w.v377735 ST.w196975 (fun α ω => w205776 w008238 X ω α) := by
        rw [hXκ]; simp only [w672854, w178017.v377735, ST.w524077]
      have e2 : w672854 (fun ω => Z ω + κ (U ω, w249891 ω)) = w.v377735 ST.w196975 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [w672854, w178017.v377735, ST.w524077]
      rw [e1, e2]
      exact hps
    have ho' : dist w702171 w554117 ≤ Fintype.card σ * s₀ * (20 * ST.w454187.e + 20 * w067262 ST) :=
      w.w296375 ST.w121925 hs'₀ (fun α ω => w359468 (fun _ => ST.h) ST.D w249891 W ω α)
        (fun α ω => w029214 ST V₀ H L ω α) (w834876.1 w458156).1 (w834876.1 w261596).1 hn1
        (fun α => (w454424 α).trans hn3)
    have w880602 : ∀ B : w036615, B.Is W → -(∑ α, s α * w604244 sc.n (w775606 g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.w454187.e * sc.T ^ 2)) ≤ w530770 w702171 (B.v480196 w.A.tow058570) :=
      fun B hB => w512405 ST hσ hs hs₀ hq hz _ (w834876.1 w458156).1 W B hB
    have w041845 : w225675 ((w094317 ⊞₂ w702171) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      w025047 ST w473158 hf hP hσ hs hs₀ w994217 hq hz (fun α ω => U ω α) w979880
        (fun α ω => w359468 (fun _ => ST.h) ST.D w249891 W ω α) w458156 Z (w063112.w812984 hZU)
    have key := w514952 hI P m (w214300 s') (w090835 hs'₀) (fun E hE => w981644 s' hE) w672854 w913280 w608411
      Z G Y₀ U w249891 W w753579 hZU w983949 w082042 hW heU he₀ w377239 w939756 w621978 w866957 w848723 w821633 w102964 w203293 κ κ' w008238 w504167 w372342 w485397
      w789497 w018422 w437305 ho ho' w880602 w041845
    have hB : w672854 (fun ω => Z ω + κ (U ω, w249891 ω)) = w.v377735 J fun α ω => X ω α := by
      simp only [w672854]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = w392675 w.A.tow058570 (fun α ω => w008047 q ST.w166199 (fun _ => ST.h) ST.D P
        (w708559 q ST.w166199 (fun _ => ST.h) ST.D P X U (w180815 (fun _ => ST.h) ST.D V₀ Y₀)) U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', w008047]; ring
    have hR : (w094317 ⊞₂ w554117) ⊞₂ s₀ • w851296 w.A.tow058570 G = w733106 ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : w225675 (w.v377735 J fun α ω => X ω α) ≤ 3 * sc.T :=
      w162635 ST w473158 hf hP hσ hs hs₀ w994217 hq hz (fun α ω => X ω α) hX
    have w458178 : 0 ≤ η := dist_nonneg.trans w018422
    have hΦ : 0 ≤ w067262 ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.w454187.e := ST.w454187.w126749
    have w810885 : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.w454187.e + 20 * w067262 ST) := by positivity
    have w543778 : w225675 (w.v377735 J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.w454187.e + 20 * w067262 ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.w454187.e + 20 * w067262 ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (w081091 sc.n (S α).w321324 (w775606 g (S α) (hi α) (s α) P (s α) 0) -
          w604244 sc.n (w775606 g (S α) (hi α) (s α) P (s α) 1)) =
        ∑ α, s α * w081091 sc.n (S α).w321324 (w775606 g (S α) (hi α) (s α) P (s α) 0) -
          ∑ α, s α * w604244 sc.n (w775606 g (S α) (hi α) (s α) P (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, w543778]

end w883580
