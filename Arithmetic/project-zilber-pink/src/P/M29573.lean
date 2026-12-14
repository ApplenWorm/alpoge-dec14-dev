import P.M97992
import P.M90647
import P.M01271

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w167885.w803503
open Matrix w581521.w933418 w128585 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w397618 (w534253 w057085 Is w954675)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} {o : w057085 T D} {m : T.w558391} {ε : m.κ ≃ Fin (C.r 3)} {W : w128585 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : w295602 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
theorem w287908 {ℱ : ℕ → ℕ} {S : w911996} (w983202 : w399838.w265480 ℱ) (w050328 : w701186.w193571) (star : w701186.w907405) (w059037 : w701186.w992922) (w733006 : v169275.w211167) (w072722 : w243304.w909851) (off : w245507) (w318025 : w262357) (a1 : v191352)
    (a3 : w800264) (w208129 : v132643.w329567) (w338389 : w399838.M.w270291 S) (all : w399838.M.w588762 ℱ S) (w282052 : w399838.M.w337583 ℱ) (w460962 : w399838.M.w828008 ℱ S) (w828527 : w399838.M.w481760 ℱ S) (w978769 : w399838.M.w473056 ℱ) (a2 : w399838.M.v011509 ℱ S)
    (nm : w399838.M.w050441 ℱ S) (w988505 : w399838.M.w462100 ℱ) (w942729 : w399838.M.w481345 ℱ S) (w531508 : w399838.C.w007885 ℱ) : w399838.M.w857780 (fun R => ℱ (ℱ R)) S := by
  intro D 𝔱 T o m x R w007793 z₀ xs ε li
  have := w983202.v157470 w007793.1.1
  have := w007793.1.2.1.1
  have w641148 := w007793.2.1
  have is := z₀.is
  have rat := xs.v343061
  have w113447 := w282052 T m R z₀.v388347
  have w374330 := w460962 D _ 3 T o m R z₀
  have al := fun p hp n v => w399838.M.w815837 (all D D R w007793.1 w007793.1) (p := p) hp v n
  have up := w978769 T m R z₀.v388347.1
  replace a2 := a2 D _ 3 T o m R z₀ rfl
  have w249014 := w828527 D _ 3 R w007793.1 z₀.v836415 (w072722 D _ 𝔱 w641148).1 w007793.2.2.1
  replace w338389 := w338389 D _ 3 T o m R z₀ rfl
  have w023185 : m.v542217 (w399838.M.w976467 R) x := xs.w091031
  obtain ⟨s, l, H, ν, 𝒬, E₀, w833695, w296653⟩ := w988505 D R w007793.1
  obtain ⟨R', _, N₀, w110838, _, -, w269440, w531508⟩ := w531508 T D o _ m is _ ε (ℱ R) s l H ν 𝒬 E₀ is li (w942729 D _ 3 T o m R z₀) w833695 w296653
    (nm D _ R rfl w007793.1 3 z₀.v836415).ζ
  have sh : w464112.w703714 s H (-ν) := ⟨w833695.w739279.1, w833695.w739279.2.1, fun i => by rw [w833695.w739279.2.2, dotProduct_neg, neg_add_eq_sub]⟩
  have le : (w399838.M.w976467 R ≤ w399838.M.w976467 R' ∧ w399838.M.w976467 (ℱ R) ≤ w399838.M.w976467 R') ∧ w399838.M.w976467 (ℱ R) ≤ w399838.M.w976467 R' ∧ w399838.M.w976467 R ≤ w399838.M.w976467 R' := ⟨⟨w399838.M.w838905, w399838.M.w838905⟩, w399838.M.w838905, w399838.M.w838905⟩
  have k₀ : w399838.M.w976467 R' ≤ w399838.M.w976467 (ℱ (ℱ R)) := w399838.M.w838905
  obtain ⟨W, ψ, sz, t, un, w531508⟩ := w531508
  obtain ⟨f1, f2, w207706, w816711, w337210, w182488, w544219, w075745⟩ := w531508 id
  obtain ⟨g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795, w762454, w154881, w265582⟩ := a1 D _ s _ T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s _ ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s _ T o m ε W ψ l H N₀ t f1 f2
  have A : W.w706838 H N₀ := ⟨f1, g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795, w762454, w154881, h1, h3, f2, w207706, h2, w816711, w337210, w182488, w544219, w075745⟩
  clear f1 f2 w207706 w816711 w337210 w182488 w544219 w075745 g1 g2 w731638 w969539 w120277 w393090 w002667 w817409 w029795 w762454 w154881 h1 h2 h3 w531508
  have b := w059037 T D D o 1 _ m ⟨1, w150567⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → v921748 p → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ℱ R < p ∧ ℱ R < p) ∧ ℱ R < p ∧ ℱ R < p :=
    fun p hp n v => have q := not_le.1 (mt (fun h => (hp.dvd_factorial.2 h).trans w269440) n)
      ⟨⟨((w399838.M.w336578 w983202 R D.n three_pos :) p hp q v.V v.lt).2 3 Nat.prime_three dvd_rfl, q, q⟩, q, q⟩
  have w166225 : ∀ d, 0 < d → w143928 (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, -ν, N₀, _, W, sh, ⟨w399838.M.w587893 w833695.sz.1 (w983202.m768693 _), w110838, k₀, sz⟩, (Nat.factorial_dvd_factorial (by omega)).trans w269440, le.1.1, A, fun p hp n v d hd => ?_, w265582, fun p hp n v r m₀ δ w991681 => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, w042049, w182631⟩ := nd p hp n v
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (w166225 d hd.1).1 (w166225 d hd.1).2
    exact ⟨a3 _ _ B (w166225 d hd.1) (w793839 hp v.lt n) L (w050328 T m _ p (w113447 p hp p1 _ v.lt) B q (u p hp ⟨(w166225 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      w646014 A t w318025 fun g k => (w374330 p hp p2 _ v.lt v.lt (al p hp w042049 v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have w682313 : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have w915672 := (hp.coprime_iff_not_dvd.2 w682313).symm
  have w368920 : ∀ (M : ℕ) B, M.Coprime p → w701186.w816164 (D' := D) o 1 M B → m.v080436 B → m.w862183 v.V B := fun M B c L q =>
    w991681.w072863.w368920 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, w143928 M → M.Coprime p → W.w862183 v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (w793839 hp v.lt n) L (w368920 M _ c L q)
  have pr : ∀ a ∈ w399838.M.w976467 R', a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (w351412 hp v.lt k (w991681.one a h k)).imp fun z =>
    un p v hp n _ (sub_mem h (intCast_mem _ z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim w682313 n, w991681.w729349.1, pr⟩, et', fun d c => ⟨et' _ (w166225 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (w915672.mul_left (c.pow_left 2)), w646014 A t w318025 fun g => w991681.w072863.iso d g c⟩, w225675 A t w318025 w991681.w072863.w113447,
    (al p hp w042049 v).2.1, w222038 t w059037 w318025 A v, w265926 t w059037 w318025 A w208129 w991681.w072863.w113447 (up p hp w182631 _ v.lt) w368920, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' w991681.w729349.1, fun b _ => v163401 w991681.w729349.2 b⟩
  have := A.fin.1
  have fx := w307835 hp.ne_zero w991681.w729349.1 pr i
  obtain ⟨w209388, ⟨u, mk⟩, -⟩ := w249014 σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := w991681.w072863.w059037
  have cg : ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1 := fun M c => ((w991681.w883369.w719260 M 0 c).2.1 w340002 σ _ u (fun i i' => by
    simpa only [w640040] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (w642268 t w059037 pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, w007888, w001209, co, mv⟩ := w338389 σ _ _ u M B (fun a h => fx a (le.2.2 h)) mk lv.1 L q (cg _ (w915672.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => w711549 A t w318025 w733006 w991681.w072863.w113447 lv L q w209388 mk (cg _ (w915672.mul_left c)) w007888 mv (fun f h =>
    (star T m _ p w991681.w072863.w113447 B σ Φ x q (w368920 M B c L q) w007888 (fun a k h => i a h k) w001209 co pt rat (mv x x u (by rwa [w640040])
      (cg _ (w915672.mul_left c)) fun k => (fx _ (le.2.2 (w023185 k))).symm) f h).imp_right And.left) pt act⟩
end w581521.w167885.w803503
