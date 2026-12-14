import P.M27032
import P.M80035
import P.M42255
import P.M34613
import P.M91825
import P.M94583
import P.M24435

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w837530.w802580
open Matrix w581521 w175273 w175273.w892357 w175273.w129794 Set Filter MvPolynomial
open w299695 (w042895)
theorem w567301 (n δ : ℕ) : {χ : w295602 n ℚ | w384056 δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem w204282 (a : w481439) (y : w037870) (d : w262357) (t : w432984) (lc : w390167) (w293545 : w390190) (w109143 : w781405) (ch : w442062) (w807418 : w277387) (fx : w935359) (im : w710694)
    (he : w399838.K.w841765) : w058488 := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, w654583, ⟨c, w085098, w113447⟩, w111452, b⟩ := lm.w499190
  obtain ⟨𝒯, w457948⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := v071449.v233583 y.cone ch w109143 h₀
  have top : v232593 D μ₀ ⊤ = v202846 D μ₀ := Set.ext fun μ => and_iff_left (w581521.L.w395428.2 fun _ => trivial)
  obtain ⟨ad, -, w784294⟩ := (w293545 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have w962180 : w496948 (e.w573261 ⊤) (e.σ μ₀) := ⟨ad.1.w831843 a.l, w581521.L.w115923 ad.2⟩
  obtain ⟨G, Φ, π, w656176⟩ := w281695 a y d t lc (w965372 a).w367541 M0 w654583 w962180
  have w743629 := (lm.alg _ _ w962180).1
  rw [w784294, top] at w656176 w743629
  have X := fun μ m => w656176.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ w281062 D.v906890 μ₀ Γ δ, ∀ p ∈ v202846 D μ₀, F p ≠ 0 → ∃ P, w042895 univ c P ∧
      eval (w228768 (w228282.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ v202846 D μ₀, F μ = 0 → eval (w228768 (w228282.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (w567301 n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      w884787 w109143 fx im h₀ e a y w807418 gp w113447 b k s w656176 (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (w965372 a) M0 w457948 w743629).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := w743629.1
  choose k Q w087246 w105579 w358612 using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := w171100 Q
  have w044465 : ∀ {c P}, w042895 univ c P → ∀ μ ∈ v202846 D μ₀, ∀ z ∈ w059429 M {e.σ μ},
      (eval (w228768 (w228282.co M) θ z) P = 0 ↔ eval (w228768 (w228282.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    w228282.w858241 ⟨_, _, h, h', rfl⟩ (w369028 y (a.b.w860498 g r M c w085098 w113447) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (w215508 K gp.1 (Θ := fun μ => w228768 (w228282.co M) θ (e.σ μ)) (fun i => ⟨_, ((w205455.w435763 w109143 h₀ e a y M i.1).mul
      (w205455.w528608 w109143 h₀ e a y (b.w499379 i.2))).v144078 w109143 h₀⟩) (fun μ m => w457948.ne _ (X μ m)) (fun γ u μ m => (w369028 y (a.b.w860498 g r M c w085098 w113447) b (X μ m)
        ((gp.2.2 μ m _ (w399734 (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [w581521.L.w611040, add_zero, mul_one]⟩)).1)
          (H := w384056) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ w281062 D.v906890 μ₀ Γ _ | ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ w059429 M (e.σ '' V)) => z₀.le (w253176 (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | w042895 univ _ P ∧ ∀ z ∈ w059429 M (e.σ '' V), eval (w228768 (w228282.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, w630743, w367541⟩ := q _ ⟨f, v⟩ ((congrFun (w358612 ⟨f, v⟩) z).symm.trans_ne x)
    w367541 (u _ ⟨⟨⟨_, h2 j w630743, w087246 j⟩, w105579 j⟩, fun z v => (congrFun (w358612 j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, w042049⟩ := h1 F (s v) p m' x
  refine p2 ((w044465 p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (w044465 p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (w042049 μ (w.le m).1 ((w.le m).2 F v))
end w837530.w802580
