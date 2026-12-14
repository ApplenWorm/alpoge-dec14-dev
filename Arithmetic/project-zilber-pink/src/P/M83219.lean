import P.M65788
import P.M94583
import P.M80572

set_option autoImplicit false
noncomputable section
namespace w175273.Sc
open Matrix Complex w581521 w581521.L w175273.v071449 w175273.w129794 Set Filter Topology w892357
open w228282 (co)
open w228282.w468798 (w370598 w719675)
theorem w663144 {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : w810138.w478944 (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ w719675 θ c₀ 𝒰 T' = w719675 θ c₀ 𝒰 T := by
  obtain ⟨s, s0, e⟩ := h
  have p : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by simp [e, Finset.prod_mul_distrib]
  refine ⟨fun u => p ▸ mul_ne_zero (pow_ne_zero _ s0) u, funext (Option.rec ?_ fun k => ?_)⟩
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [p, e, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ s0)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [e]; exact mul_div_mul_left _ _ s0
variable {n g r : ℕ} {B : w892357 g} {D : w194980 n} {μ₀ : w295602 n ℂ} {𝔲 : w228282.Sub r} {A : Set (w295602 n ℂ)}
theorem w266293 {Γ k χ} {f : w196953 D μ₀ → ℂ} (h : w232148 D.v906890 μ₀ Γ k χ f) : w232148 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem w040329 (w109143 : w781405) (fx : w935359) (h₀ : μ₀ ∈ w715738 D) (e : v200799 D μ₀ r B 𝔲) : w632472 D μ₀ :=
  ⟨(w109143 n D μ₀ h₀).1, fun μ m => ((w109143 n D μ₀ h₀).2.1 μ m).1, fun μ m => (fx n D μ₀ h₀ g r B 𝔲 e μ m).2.elim fun _ u => ⟨_, u.1⟩,
    fun μ F F' u => (fx n D μ₀ h₀ g r B 𝔲 e μ u.1).1 F F' u⟩
variable (a : w481439) (y : w037870) (w965372 : w048350) (d : w262357) (t : w432984) (lc : w390167) (w914363 : w918180) (al : w809032) (w109143 : w781405) (gp : w993993)
  (w807418 : w277387) (fx : w935359) (im : w710694)
include a y w965372 d t lc w914363 al w109143 gp w807418 fx im
theorem w794211 (h₀ : μ₀ ∈ w715738 D) (e : v200799 D μ₀ r B 𝔲) {l x} (w962180 : w496948 l x) (s : A ⊆ v202846 D μ₀) (eA : v460018 l x = e.σ '' A) :
    ∃ (Γ : _) (G : v783488.w207321) (ν : v783488.w541248 G → _), w642604 D μ₀ Γ A (w492462 D μ₀) ν := by
  obtain ⟨M₀, M0, h⟩ := w228282.w143928.v873474 (w228282.w143928.v873474 (a.b.w043067 g) (gp n D μ₀ h₀ g r B 𝔲 e))
    (w228282.w143928.v873474 (w914363 g) (w228282.w143928.v873474 (a.b.w866508 g) (w084031 a d w914363 al g)))
  obtain ⟨M, M0, w654583, w882884⟩ : ∃ M, 0 < M ∧ 3 ∣ M ∧ M₀ ∣ M := ⟨3 * M₀, by omega, dvd_mul_right _ _, dvd_mul_left _ _⟩
  obtain ⟨⟨⟨c, w085098, w113447⟩, Γ, gp⟩, w914363, mu, a0⟩ := h M M0 w882884
  obtain ⟨𝒟⟩ := mu r 𝔲 e.w419095.1
  obtain ⟨κ, θ, w111452, b⟩ := y.base B.D M M0 w654583
  have w841755 := a.b.w860498 g r M c w085098 w113447
  obtain ⟨⟨𝒯, w457948⟩, -⟩ := w914363 r 𝔲 𝒟 w654583 B _ θ w111452 b
  obtain ⟨G, Φ, π, w656176⟩ := w281695 a y d t lc w965372.w367541 M0 w654583 w962180
  have w743629 := (a0 r 𝔲 𝒟 w654583 B _ θ w111452 b _ _ w962180).1
  rw [eA] at w656176 w743629
  obtain ⟨ι, i⟩ : ∃ ι : B.P r → w295602 n ℂ, ∀ μ ∈ v202846 D μ₀, ι (e.σ μ) = μ :=
    let ⟨l, _, i⟩ := im n D μ₀ h₀ g r B 𝔲 e; ⟨fun z => l (w228282.w779923 z.1, v337716 z.2), fun μ m => (i μ m).1.symm⟩
  have X : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  have n1 : ∀ v ∈ G.X, ι (Φ v) ∈ A ∧ e.σ (ι (Φ v)) = Φ v := fun v m => by
    obtain ⟨μ, u, w⟩ := w656176.im.1.le ⟨v, m, rfl⟩
    rw [← w, i μ (s u)]; exact ⟨u, rfl⟩
  have w802905 := fun μ m μ' m' => (gp.2.2 μ m μ' m').1.trans w413230
  have c1 : ∀ M k, (fun μ => co M (e.σ μ).1 k) ∈ w492462 D μ₀ := fun M k =>
    let ⟨_, f, u, v⟩ := w205455.w433704 w109143 h₀ e a y M k; ⟨f, w343280 u, v⟩
  have c2 : ∀ φ ∈ B.D.w414667, (fun μ => φ (e.σ μ).2) ∈ w492462 D μ₀ := fun φ h =>
    let ⟨f, u, v⟩ := w205455.w337657 w109143 h₀ e a y h; ⟨f, w343280 u, v⟩
  have w915672 : ∀ k, (fun μ => w228768 (co M) θ (e.σ μ) k) ∈ w492462 D μ₀ := fun k => mul_mem (c1 M k.1) (c2 _ (b.w499379 k.2))
  refine ⟨Γ, G, fun v => ι (Φ v), gp.1, ⟨w656176.w026007, Subset.antisymm (image_subset_iff.2 fun v m => (n1 v m).1) fun p u =>
    let ⟨v, m, w⟩ := w656176.im.1.ge ⟨p, u, rfl⟩; ⟨v, m, (congrArg ι w).trans (i p (s u))⟩, s⟩, fun F u v m => ?_, fun q m u => ?_, fun p u => ?_⟩
  · obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ (s (n1 v m).1)).2
    have w464246 : AnalyticAt ℂ (fun w i j => MvPolynomial.eval (v811181 (Φ w)) (L i j)) v := analyticAt_pi_iff.2 fun _ =>
      analyticAt_pi_iff.2 fun _ => w228282.w468798.P.w239122 (w656176.w464246 v m).1 _
    rw [(n1 v m).2] at f1
    refine w667706 u w464246 (((G.op.eventually_mem m).and (w900595 w464246.continuousAt f1.2.2)).mono fun w z => ⟨s (n1 w z.1).1, ?_, z.2⟩)
    have := f2 _ (s (n1 w z.1).1)
    rw [(n1 w z.1).2] at this
    exact this
  · obtain ⟨_, ⟨k, P, -, -, rfl⟩, f2, w207706⟩ := (v805736.w446365.w844588.1 w743629.1).2 _ (X q m) fun ⟨β, u1, δ, w780697, _, ⟨p, w, rfl⟩, z⟩ =>
      let ⟨γ, v, z⟩ := (w802905 p (s w) q m).1 ⟨β, u1, δ, w780697, _, rfl, z⟩; u ⟨γ, v, p, w, z⟩
    exact ⟨_, w047497 w915672 P, f2, fun p' ⟨γ, v, p, w, z⟩ => w207706 _ (w253176 (singleton_subset_iff.2 (mem_image_of_mem _ w))
      ((w802905 p (s w) p' (z ▸ w176342 gp.1 v (s w))).2 ⟨γ, v, z⟩))⟩
  obtain ⟨c₀, 𝒰, c0, w613781, un⟩ := w405995 a y w965372 M0 w113447 b w457948 (X p (s u))
  obtain ⟨U, o⟩ := un _ G Φ π w656176 w743629
  have w905775 : (fun μ => ∏ k ∈ 𝒰, w228768 (co M) θ (e.σ μ) k) ∈ w492462 D μ₀ := by
    have := prod_mem (S := w492462 D μ₀) fun k (_ : k ∈ 𝒰) => w915672 k
    rwa [Finset.prod_fn] at this
  obtain ⟨O, w228463⟩ : ∃ O, O = {μ ∈ v202846 D μ₀ | ∏ k ∈ 𝒰, w228768 (co M) θ (e.σ μ) k ≠ 0} := ⟨_, rfl⟩
  have w383179 : ∀ μ ∈ O, w228768 (co M) θ (e.σ μ) c₀ ≠ 0 := fun μ m => Finset.prod_ne_zero_iff.1 (w228463.le m).2 _ c0
  have w570428 := fun v (m : v ∈ U.Ω) => n1 v (o.om.le m).1
  refine ⟨_, _, U, O, fun μ => w719675 (w228768 (co M) θ) c₀ 𝒰 (e.σ μ), w228463.ge ⟨s u, w613781.2⟩, ⟨_, w905775, w228463⟩, ⟨o.w131620, o.conn, o.om.trans
    (Set.ext fun v => and_congr_right fun m => ?_)⟩, ⟨fun v m => by rw [o.x, (w570428 v m).2], Option.rec (w826529 (mul_mem (w908427 (pow_mem (w915672 c₀) 𝒰.card))
      (w048207 w905775 fun μ m => (w228463.le m).2)) fun _ _ => div_eq_mul_inv _ _) fun k => w826529 (mul_mem (w908427 (w915672 k)) (w048207 (w915672 c₀) w383179))
        fun _ _ => div_eq_mul_inv _ _⟩, fun γ v μ m => ?_, fun v m v' m' z => (w802905 _ (s (w570428 v m).1) _ (s (w570428 v' m').1)).1 ?_,
          fun Λ le F ⟨k, S, f, f1, f2⟩ => ?_⟩
  · rw [w228463, mem_preimage, mem_preimage, mem_sep_iff, (n1 v m).2]
    exact and_congr_left' (iff_of_true ((n1 v m).2 ▸ X _ (s (n1 v m).1)) (s (n1 v m).1))
  · have m' := w176342 gp.1 v (w228463.le m).1
    have := w663144 c₀ 𝒰 (w369028 y w841755 b (X μ (w228463.le m).1) ((w802905 μ (w228463.le m).1 _ m').2 ⟨γ, v, rfl⟩)).1
    exact ⟨w228463.ge ⟨m', this.1 (w228463.le m).2⟩, this.2⟩
  · rw [(w570428 v m).2, (w570428 v' m').2]; exact o.sep v m v' m' z
  have w040329 := w040329 w109143 fx h₀ e
  have w207706 := fun χ m => w266293 (D := D) (f1 χ m).1
  obtain ⟨φ, g1, ⟨q, N, i, j, σ, d1, d2⟩, g2, w731638⟩ := v054334 a w109143 w807418 fx im h₀ e gp le y.lv w841755 b w207706 c₀
  obtain ⟨ψ, p1, p2⟩ := v034202 w040329 (σ := σ) (q := q) d1 (fun μ F z => (d2 μ F z).1) w207706
  refine ⟨fun μ => φ (e.σ μ), w826529 (mul_mem (pow_mem (w908427 p1) N) (mul_mem
    (pow_mem (w048207 (c1 M c₀.1) fun μ m => left_ne_zero_of_mul (w383179 μ m)) i)
    (pow_mem (w048207 (c2 _ (b.w499379 c₀.2)) fun μ m => right_ne_zero_of_mul (w383179 μ m)) j))) fun μ m => ?_, fun μ m => ?_, g2, fun β xl => ?_⟩
  · obtain ⟨F, z⟩ := w040329.ex μ (w228463.le m).1
    exact (d2 μ F z).2.trans (congrArg₂ (· * ·) (congrArg (· ^ N) (p2 μ F z).symm) rfl)
  · obtain ⟨F, z⟩ := w040329.ex μ (w228463.le m).1
    exact (g1 μ F z (w383179 μ m)).trans (f2 μ F z).symm
  · obtain ⟨C, h⟩ := (w731638 _ G Φ π 𝒰 U (image_mono s) w656176 c0 o).2 β xl
    exact ⟨C, fun u u1 w780697 => (congrArg (fun z => ‖φ z‖) (w570428 _ (xl.2.1 (show 0 < u.im from one_pos.trans_le w780697))).2).trans_le (h u u1 w780697)⟩
theorem w307560 (w603763 : w594480) (h₀ : μ₀ ∈ w715738 D) (e : v200799 D μ₀ r B 𝔲) {l x} (w962180 : w496948 l x) (s : A ⊆ v202846 D μ₀) (eA : v460018 l x = e.σ '' A)
    (ne : A.Nonempty) (us : w032288 D A) {Γ} (ar : v724242 D μ₀ Γ) : w810138.F.w989219 (v202846 D μ₀) (w382262 D μ₀ Γ) (w228282.v954721 (Eqv D Γ) A) :=
  let ⟨_, _, _, k⟩ := w794211 a y w965372 d t lc w914363 al w109143 gp w807418 fx im h₀ e w962180 s eA
  let ⟨q, σ, q0, d1, d2⟩ := w807418 n D μ₀ h₀ g r B 𝔲 e
  gen (w040329 w109143 fx h₀ e) (v783488.P.w279251 a.G.f.w575371) w603763 h₀ k w109143 (σ := σ) (q := q) q0 d1 (fun μ F z => (d2 μ F z).1) ne us ar
theorem w826868 (w603763 : w594480) (em : w420961) (w293545 : w390190) : w998125 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, u1, w780697, ⟨μ, m⟩, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨ad, -, w784294⟩ := (w293545 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u1 μ m
  exact w307560 a y w965372 d t lc w914363 al w109143 gp w807418 fx im w603763 h₀ e ⟨ad.1.w831843 a.l, w115923 ad.2⟩ (fun _ u => u.1) w784294 ⟨μ, m⟩
    (fun s u p v => ⟨((w109143 n D μ₀ h₀).2.1 p v.1).1 s (w262235 u), by
      rw [w784546 v.1 (w262235 u)]; exact add_mem v.2 (Submodule.span_mono (image_mono w780697) u)⟩) ar
end w175273.Sc
