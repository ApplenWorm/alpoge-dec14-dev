import P.M07181
set_option autoImplicit false
noncomputable section
namespace w581521.w240050
open Matrix Complex Filter Topology w172291 w524098
open w581521.w964983.P (w902096 w733844 w963817 v834731 w893910 w611667)
open v783488.w851393 (w206181)
open w964983 (v930430)
open w810138 (w478944)
open w400646 (w317114 w713768 w746218 w359074)
def w742610 : Prop := ∀ (D : w063846) (K : w151962 D), ∃ (C : D.v410370) (w : ℕ → ℕ), (∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ w053045 M (w M) (C.θ M)) ∧
  ∀ σ y y' u, C.w180751 σ y y' u → σ (C.ζ 3) = C.ζ 3 ∧ ∃ c : w773707 D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ K.w031389 c (w 3) (C.θ 3) (C.θ 3)
namespace w707307
variable {D : w063846} {K : w151962 D} {Y : w886607 D} {N w : ℕ} {x y : w295602 D.n ℝ} {c d : w773707 D} {f g : w585939 D} {ζ : ℂ} {e : w427199 D.n ℝ}
  {u v : ℕ → w427199 D.n ℤ} (cn : w964983.w731612) (w040329 : w650551) (w648164 : w410158) (it : w291498) (w537118 : w964983.w388141) (c2 : F.w171972) (un : w747509) (w899098 : v568754.w950072)
theorem w462446 (Y : w886607 D) : w053045 3 (Y.w 3) (Y.η 3) := (Y.bs 3 three_pos dvd_rfl).2.1
theorem w000367 {κ : Type} {a b : κ → ℂ} : w478944 a b → w478944 b a := fun ⟨s, h, e⟩ => ⟨s⁻¹, inv_ne_zero h, by rw [e, inv_smul_smul₀ h]⟩
theorem w161263 {κ : Type} {a b c : κ → ℂ} : w478944 a b → w478944 b c → w478944 a c := fun ⟨s, h, e⟩ ⟨t, h', e'⟩ =>
  ⟨t * s, mul_ne_zero h' h, by rw [e', e, mul_smul]⟩
include w648164
include it in
theorem move (w384715 : w705571) (w925231 : w846882) (j : K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3)) (T : w052118 c.σ (K.w031389 · (Y.w 3) (Y.η 3) (Y.η 3))) {ι : Type}
    [Fintype ι] (w : ι → ℕ) (F F' : ι → w585939 D) (h : ∀ i, Y.w 3 ∣ w i ∧ F i ∈ D.w414667 ∧ w879198 D (w i) (F' i) ∧ K.J c (w i) (F i) (F' i))
    (hx : x ∈ D.X) : ∃ d : w773707 D, d.σ = c.σ ∧ d.y = x ∧ K.w031389 d (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ i, K.J d (w i) (F i) (F' i) := by
  choose n hn using fun i => (h i).1
  obtain rfl : w = fun i => Y.w 3 * n i := funext hn
  obtain ⟨b, w747348, -, w658652, -, -, i⟩ := (w648164 D K c).2.2.2.2.2.2.1
  obtain ⟨G, g1, g2⟩ := w384715 D K _ _ _ (w462446 Y) b _ D.X ι n F' w400646.w889667 (w925231 D x hx).2.1 (fun x m => by
    obtain ⟨a, a1, a2, a3⟩ := (T x m).1
    obtain ⟨a', w560602, -, w531508, -, -, w142267⟩ := (w648164 D K a).2.2.2.2.2.2.1
    exact ⟨a', by rw [w560602, a1, w747348], w531508.trans a2, fun l => (w142267 _ _ _).1 (a3 l)⟩) b.ok.2.1 (fun l => (i _ _ _).1 (j l)) fun l => (h l).2.2.1
  obtain ⟨a, ⟨a1, a2, a3⟩, w560602⟩ := g2 x hx
  obtain ⟨d, d1, d2, -, -, -, d3⟩ := (w648164 D K a).2.2.2.2.2.2.1
  refine ⟨d, by rw [d1, a1, w747348]; rfl, d2.trans a2, fun l => (d3 _ _ _).1 (a3 l), fun l => w317114 w648164 ((d3 _ _ _).1 (w560602 l))
    ((it D _).2.2 _ _ w400646.w889667 isPreconnected_connectedComponentIn (fun y m => ⟨(g2 y m).elim fun _ k => k.1.2.1 ▸ w497653.w499379 w648164 (k.2 l),
      (it D _).1.1 (h l).2.1.1 y m⟩) _ b.ok.2.1 ((w497653.w145165 w648164 (g1 l)).1 ((i _ _ _).1 (h l).2.2.2))) fun _ _ => rfl⟩
theorem v758432 (a : K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3)) (hx : x ∈ D.X) (b : w478944 (Y.η 3 x) (c.σ ∘ Y.η 3 c.y)) : ∃ δ ∈ D.w499190 3, c.y' = v089970 δ x :=
  (w462446 Y).1.elim fun _ k => (k.1.sep _ hx _ c.ok.2.1).1 (w161263 b (w000367 (w746218 w648164 a)))
include cn c2
include un in
theorem w118672 (he : w705121 D e) (a : K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3)) (b : K.w031389 d (Y.w 3) (Y.η 3) (Y.η 3)) (e1 : d.σ = c.σ) (e2 : d.y = c.y)
    (w694113 : d.y' = c.y') (k : Y.w 3 ∣ w) (h : K.J d w f g) : K.J c w f g := by
  obtain ⟨j, rfl⟩ := k
  obtain ⟨-, β, w747348, w583709, -, w810668⟩ := un D K _ _ _ (w462446 Y) e c d _ he a e1 w694113 b
  obtain rfl := v456095 c2 w747348 c.ok.1 (w583709.symm.trans e2)
  exact w317114 w648164 ((w810668 j f g).1 h) (fun x m => by rw [w240050.K.w081364, L.w533388, w240050.K.w944984 cn m]) fun _ _ => rfl
include it w537118
theorem w520274 (w314287 : 0 < N) (w447294 : 3 ∣ N) (h : w704268 K Y ζ d v) {A γ β} (m : γ ∈ D.w499190 3) (m' : β ∈ D.w499190 3) (a : w062698 K Y d N 1 1 A 1)
    (b : w062698 K Y d N 1 γ A β) : w277309 (ZMod N) (v N) * w277309 (ZMod N) γ.1 = w277309 (ZMod N) β.1 * w277309 (ZMod N) (v N) := by
  obtain ⟨A', l, -⟩ := h.w265582 N w314287 w447294
  obtain ⟨β₁, p1, p2⟩ := l 1 (one_mem _)
  obtain rfl := v777704 cn w314287 w447294 (one_mem _) (a.r w648164 it w537118 w314287 w447294 (one_mem _) (one_mem _) (p2.v122109 cn w648164 w314287 w447294 (w412582 (h.wr N w314287).1) p1))
  obtain ⟨β', w087246, w105579⟩ := l γ m
  rw [w105579.1, v709014 cn c2 w314287 w447294 m' w087246 d.ok.1 (b.det cn w648164 it w537118 w314287 w447294 m) (b.r w648164 it w537118 w314287 w447294 m' w087246 w105579.2 _ d.ok.1)]
include w899098
theorem w780557 (el : w159209) (w733344 : w646023) (hk : w785010) (mk : w167885) (he : w705121 D e) : ∃ N₀, 0 < N₀ ∧ ∀ M (c : w773707 D), 0 < M → 3 ∣ M → c.σ ζ = ζ →
    (∀ i j, c.σ (e i j) = e i j) → w052118 c.σ (K.w031389 · (Y.w 3) (Y.η 3) (Y.η 3)) → w161820 K Y (N₀ * M) c → ∃ u, w704268 K Y ζ c u ∧ w217210 M (u M) 1 := by
  obtain ⟨N₀, w314287, H⟩ := mk D e he
  refine ⟨N₀, w314287, fun M c M0 w654583 z s T G => ?_⟩
  obtain ⟨ν, t, hν⟩ := hk D K _ _ _ (w462446 Y) e c he s G.1 T
  have nu : ∀ N, 0 < N → 3 ∣ N → ∀ f f', w879198 D (Y.w N) f → D.w387038 N (Y.w N) f' → K.J c (Y.w N) f f' → ∀ γ ∈ D.w499190 3, ∀ β,
      ν N (w430843 γ) = w430843 β → K.J c (Y.w N) (w964983.v276258 D γ (Y.w N) f) (w964983.v276258 D β (Y.w N) f') := fun N a b f f' => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    rw [k]
    intro p q r γ m β i
    have := hν N j f f' _ a b ((el D).2.2.1 γ m) p q r
    rwa [i, w400646.w536385, w400646.w536385] at this
  have w408590 : ∀ N, 0 < N → 3 ∣ N → ∀ A B, w062698 K Y c N A 1 B 1 → ∀ γ ∈ D.w499190 3, ∀ β ∈ D.w499190 3, ν N (w430843 γ) = w430843 β → w062698 K Y c N A γ B β :=
    fun N a b A B p γ m β m' i l => w317114 w648164 (nu N a b _ _ (w400646.v857391 cn w537118 w899098 a (w357546 w537118 a b (one_mem _) A l) m).2
      (w357546 w537118 a b (one_mem _) B l) (p l) γ m β i) (fun x q => by rw [w016286 cn m q, one_mul]) fun x q => by rw [w016286 cn m' q, one_mul]
  obtain ⟨u, u1, w780697, w991243⟩ := H M ν M0 w654583 t fun γ m => by
    have a := mul_pos w314287 M0
    have b := w654583.mul_left N₀
    obtain ⟨τ, w416359, p⟩ := G.2 _ b dvd_rfl
    have q : ∀ γ ∈ D.w499190 3, w062698 K Y c (N₀ * M) 1 γ (τ • 1) γ := fun γ m l =>
      w317114 w648164 (p γ m l) (fun x _ => by rw [one_mulVec]; rfl) fun x _ => by rw [smul_mulVec, one_mulVec]; rfl
    obtain ⟨β, w747348, w583709⟩ := (t.int _ a b γ m).1
    have := v709014 cn c2 a b m w747348 c.ok.1 ((q γ m).det cn w648164 it w537118 a b m)
      ((q γ m).r w648164 it w537118 a b m w747348 (w408590 _ a b _ _ (q 1 (one_mem _)) γ m β w747348 w583709) _ c.ok.1)
    exact ⟨β * γ⁻¹, w728312 (mul_mem w747348 (inv_mem m)) (by
      rw [Units.val_mul, map_mul, ← this, ← map_mul, Units.mul_inv, map_one]), by rw [inv_mul_cancel_right, w583709]⟩
  have wr : ∀ N, 0 < N → w850611 (w277309 (ZMod N) (u N)) := fun N a => w669610.2 ⟨(w991243 N a).2.1.elim fun v k =>
    (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((map_mul _ _ _).symm.trans ((w545402.1 k).trans (map_one _)))), (w991243 N a).1⟩
  refine ⟨u, ⟨z, G.1, w545402.2 ((w545402.1 (w780697 3 M M0 w654583)).trans (v105279 w654583 (w545402.1 u1))), w780697, wr, fun N a b => ?_⟩, u1⟩
  have cg : ∀ γ ∈ D.w499190 3, ∀ β, ν N (w430843 γ) = w430843 β → w277309 (ZMod N) (u N) * w277309 (ZMod N) γ.1 = w277309 (ZMod N) β.1 * w277309 (ZMod N) (u N) := fun γ m β i => by
    rw [← map_mul, ← map_mul]; exact w545402.1 ((w991243 N a).2.2 γ m β b i)
  have w085608 := (Y.bs N a b).2.1.2.2.1
  have : ∀ i, ∃ F, D.w387038 N (Y.w N) F ∧ K.J c (Y.w N) F (Y.η N · i) := fun i => by
    obtain ⟨j, k⟩ := (Y.bs N a b).1
    have := (w733344 D K _ _ _ (w462446 Y) e c he s G.1 T).1 j (Y.η N · i)
    rw [← k] at this
    obtain ⟨F, p, q⟩ := (this (w400646.v857391 cn w537118 w899098 a (w085608 i) (one_mem _)).2).2
    refine ⟨F, ⟨p.1, fun γ m y hy => ?_⟩, q⟩
    have w894543 := w912113 b m
    obtain ⟨β, w747348, w583709⟩ := (t.int N a b γ w894543).1
    have := w672876 it p.1 (((w537118 D).2.2 γ _ _ (w206181 m)).1 p.1) c.ok.1 ((Ab.w399097 K w648164 q).1 (w317114 w648164 (nu N a b _ _ p (w085608 i) q γ w894543 β w583709)
      (fun _ _ => rfl) fun x r => w359074 cn (w085608 i) (w728312 w747348 ((w412582 (wr N a).1).mul_right_cancel (by
        rw [← cg γ w894543 β w583709, w751940 m, mul_one, one_mul]))) r)) y hy
    rw [this]; exact (mul_div_cancel₀ _ (pow_ne_zero _ (w733844 cn (w206181 m) hy).1)).symm
  choose F f1 f2 using this
  obtain ⟨A, hA⟩ := v152324 a b f1
  have p : w062698 K Y c N A 1 1 1 := fun l => w317114 w648164 (f2 l) (fun x q => by rw [w178256 cn a b (one_mem _) q, hA x q])
    fun x q => by rw [w178256 cn a b (one_mem _) q, one_mulVec]
  have q := w408590 N a b _ _ ((p.w512079 cn w648164 it w537118 a b (one_mem _)).2 _ _ p)
  refine ⟨_, fun γ m => (t.int N a b γ m).1.imp fun β r => ⟨r.1, cg γ m β r.2, q γ m β r.1 r.2⟩, fun β m => ?_⟩
  obtain ⟨γ, g1, δ, g2, w731638⟩ := (t.int N a b β m).2
  have r : w277309 (ZMod N) (δ * β).1 = w277309 (ZMod N) β.1 := by rw [Units.val_mul, map_mul, w751940 g2, one_mul]
  have m' := mul_mem (w912113 b g2) m
  exact ⟨γ, g1, r ▸ cg γ g1 _ w731638, fun l => w317114 w648164 (q γ g1 _ m' w731638 l) (fun _ _ => rfl) fun x hx => by rw [w156840 cn a b m' m r hx]⟩

include w040329 un
theorem w967616 (w924829 : F.w311857) (w236842 : w980100.w912355) (f670928 : w612598) (w720830 : w348088) (el : w159209) (w384715 : w705571) (w925231 : w846882) (nm : w876214) (w391106 : w829226) (w733344 : w646023)
    (hk : w785010) (mk : w167885) : w742610 := fun D K => by
  obtain ⟨Y⟩ := nm D
  obtain ⟨e, he, w986238, -⟩ := f670928 D
  obtain ⟨N₁, ι, _, γ, n1, w674276, w684624⟩ := w708359 w924829 w236842 f670928 w720830 D
  choose N₀ n0 X using fun ζ => w780557 (K := K) (Y := Y) (ζ := ζ) cn w648164 it w537118 c2 w899098 el w733344 hk mk he
  choose! ξ w403721 w001776 using w391106 D K Y
  obtain ⟨w748354, w617143, w020316⟩ := v418731 (insert (ξ (N₀ 0 * 3)) (Set.range fun p : Fin D.n × Fin D.n => (e p.1 p.2 : ℂ)))
    ((Set.finite_range _).insert _) (by
      rintro _ (rfl | ⟨p, rfl⟩)
      exacts [w403721 _ (mul_pos (n0 0) three_pos), (w986238 _ _).algebraMap])
  have hz : ∀ M, ∃ ζ, (M = 3 → ζ = w748354) ∧ (0 < M → IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ w748354 = w748354 ∧ σ (ξ (N₀ 0 * M)) = ξ (N₀ 0 * M)) :=
    fun M => by
      by_cases h : M = 3
      · exact ⟨w748354, fun _ => rfl, fun _ => ⟨w617143, fun σ k => ⟨k, h ▸ w020316 σ k _ (.inl rfl)⟩⟩⟩
      rcases M.eq_zero_or_pos with rfl | M0
      · exact ⟨0, fun k => absurd k h, fun k => absurd k (lt_irrefl 0)⟩
      obtain ⟨ζ, a, b⟩ := v418731 {w748354, ξ (N₀ 0 * M)} (Set.toFinite _) (by
        rintro _ (rfl | rfl)
        exacts [w617143, w403721 _ (mul_pos (n0 0) M0)])
      exact ⟨ζ, fun k => absurd k h, fun _ => ⟨a, fun σ k => ⟨b σ k _ (.inl rfl), b σ k _ (.inr rfl)⟩⟩⟩
  choose ζ w209388 w574720 using hz
  obtain rfl := w209388 3 rfl
  have tt : ∀ {σ N}, w052118 σ (w161820 K Y N) → w052118 σ (K.w031389 · (Y.w 3) (Y.η 3) (Y.η 3)) := fun T y m =>
    ⟨(T y m).1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩, (T y m).2.imp fun _ k => ⟨k.1, k.2.1, k.2.2.1⟩⟩
  have w870515 : ∀ M (σ : ℂ ≃+* ℂ), 0 < M → 3 ∣ M → σ (ζ M) = ζ M → ∀ y ∈ D.X, ∃ c u, c.σ = σ ∧ c.y = y ∧ w704268 K Y (ζ 3) c u ∧ w217210 M (u M) 1 ∧
      w478944 (σ ∘ Y.η M y) (Y.η M c.y') := fun M σ a b s y m => by
    have T := w001776 _ (mul_pos (n0 0) a) σ ((w574720 M a).2 σ s).2
    obtain ⟨c, rfl, rfl, G⟩ := (T y m).1
    obtain ⟨u, u1, w780697⟩ := X 0 M c a b (map_zero _) (fun i j => w020316 _ ((w574720 M a).2 _ s).1 _ (.inr ⟨(i, j), rfl⟩)) (tt T) G
    obtain ⟨t, t0, p⟩ := G.2 M b (dvd_mul_left _ _)
    have w085608 := (Y.bs M a b).2.1.2.2.1
    exact ⟨c, u, rfl, rfl, { u1 with fix := ((w574720 M a).2 _ s).1 }, w780697, w000367 (w161263 ⟨t, t0, rfl⟩ (w746218 w648164 (θ' := fun x => t • Y.η M x)
      fun i => w317114 w648164 (p 1 (one_mem _) i) (fun x q => w359074 cn (w085608 i) (one_mem _) q) fun x q =>
        congrArg (t * ·) (w359074 cn (w085608 i) (one_mem _) q)))⟩
  have w824036 : ∀ {c d u v} M, 0 < M → 3 ∣ M → w704268 K Y (ζ 3) c u → w704268 K Y (ζ 3) d v → ∀ A (β : ι → w473129 D.n), w062698 K Y d (N₁ * M) 1 1 A 1 →
      (∀ i, β i ∈ D.w499190 3 ∧ w287700 K Y c _ (u (N₁ * M)) A (γ i) (β i) ∧ w062698 K Y d _ 1 (γ i) A (β i)) → w217210 M (u M) (v M) :=
    fun M a b p q A β r s => have a' := mul_pos n1 a
      w545402.2 (((w545402.1 (p.co M _ a' (dvd_mul_left _ _))).trans (w545402.1 (w684624 M _ _ (p.wr _ a') (q.wr _ a') fun i => ⟨_, (s i).2.1.1,
        w520274 cn w648164 it w537118 c2 a' (b.mul_left _) q (w674276 i) (s i).1 r (s i).2.2⟩))).trans (w545402.1 (q.co M _ a' (dvd_mul_left _ _))).symm)
  have w692049 : ∀ {c u} N, 0 < N → 3 ∣ N → w704268 K Y (ζ 3) c u → ∃ A, ∃ β : ι → w473129 D.n, w062698 K Y c N 1 1 A 1 ∧
      ∀ i, β i ∈ D.w499190 3 ∧ w287700 K Y c N (u N) A (γ i) (β i) := fun N a b p => by
    obtain ⟨A, l, -⟩ := p.w265582 N a b
    choose β hβ using fun i => l _ (w674276 i)
    exact ⟨A, β, (l 1 (one_mem _)).elim fun _ k => k.2.v122109 cn w648164 a b (w412582 (p.wr N a).1) k.1, hβ⟩
  have w018890 : ∀ {c u}, c.σ = .refl ℂ → w704268 K Y (ζ 3) c u → ∃ δ ∈ D.w499190 3, c.y' = v089970 δ c.y ∧ ∀ N, 0 < N → w217210 N (u N) δ.1 :=
    fun {c u} s p => by
      obtain ⟨δ, d1, d2⟩ := v758432 w648164 p.w403562 c.ok.1 ⟨1, one_ne_zero, by rw [s, one_smul]; rfl⟩
      obtain ⟨d, e1, e2, w694113, q⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn w040329 w648164 it w537118 el c d1 c.ok.1
        fun _ _ => w545402.2 rfl
      refine ⟨δ, d1, d2, fun N a => ?_⟩
      have a' := mul_pos three_pos a
      have b := dvd_mul_right 3 N
      obtain ⟨A, β, r, t⟩ := w692049 _ (mul_pos n1 a') (b.mul_left N₁) p
      have k := fun {f g} => w118672 (f := f) (g := g) cn w648164 c2 un he q.w403562 p.w403562 (s.trans e1.symm) e2.symm (d2.trans w694113.symm)
        (Y.bs _ (mul_pos n1 a') (b.mul_left N₁)).1
      exact w545402.2 ((w545402.1 (p.co N _ a' (dvd_mul_left _ _))).trans (v105279 (dvd_mul_left _ _) (w545402.1
        (w824036 _ a' b p q A β (fun l => k (r l)) fun i => ⟨(t i).1, (t i).2, fun l => k ((t i).2.2 l)⟩))))
  have w616915 : ∀ {c d u v} M, 0 < M → 3 ∣ M → d.σ = c.σ → d.y = c.y → w704268 K Y (ζ 3) c u → w704268 K Y (ζ 3) d v → w217210 M (v M) (u M) →
      w478944 (Y.η M c.y') (Y.η M d.y') := fun {c d u v} M a b s t p q k => by
    obtain ⟨i, u', w674330, w399631, w514551, w532452, w760360⟩ := p.v308409 cn w648164 it w537118
    obtain ⟨j, w630743, w367541, w030712, w437510⟩ := w532452.mul w648164 q (t.trans w514551.symm)
    obtain ⟨δ, d1, d2, d3⟩ := w018890 (by rw [w630743, w674330, s]; exact c.σ.symm_trans_self) w437510
    exact (Y.bs M a b).2.1.1.elim fun _ r => (r.1.sep _ c.ok.2.1 _ d.ok.2.1).2 ⟨δ, w728312 d1 (by
      rw [← w545402.1 (d3 M a), map_mul, w545402.1 k, mul_eq_one_comm.1 (w760360 M a)]), by rw [← w030712, d2, w367541, w399631]⟩
  choose! 𝒯 w228200 using fun M a b => (Y.bs M a b).2.1.1
  refine ⟨⟨Y.r, Y.η, 𝒯, ζ, fun σ y y' u => ∃ c : w773707 D, c.σ = σ ∧ c.y = y ∧ c.y' = y' ∧ w704268 K Y (ζ 3) c u,
    fun M a b => ⟨(w228200 M a b).1, (w574720 M a).1⟩, ?_, fun M σ a b s => ⟨fun y m => ?_, ?_⟩, fun y m y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, Y.w,
    fun M a b => ⟨(Y.bs M a b).1, (Y.bs M a b).2.1⟩, ?_⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨c.ok.1, c.ok.2.1, p.one, p.co, fun N a => (w669610.1 (p.wr N a)).2⟩
  · obtain ⟨c, u, p1, p2, w042049, w182631, -⟩ := w870515 M σ a b s y m
    exact ⟨_, u, ⟨c, p1, p2, rfl, w042049⟩, w182631⟩
  · rintro _ _ v ⟨d, rfl, rfl, rfl, q⟩ k
    obtain ⟨c, u, p1, p2, w042049, w182631, w682313⟩ := w870515 M _ a b s _ d.ok.1
    exact ⟨d.ok.1, d.ok.2.1, w161263 w682313 (w616915 M a b p1.symm p2.symm w042049 q (w545402.2 ((w545402.1 k).trans (w545402.1 w182631).symm)))⟩
  · rintro ⟨c, s, rfl, rfl, p⟩
    exact w018890 s p
  · rintro ⟨δ, d1, rfl, d2⟩
    obtain ⟨c, -⟩ := w870515 3 (.refl ℂ) three_pos dvd_rfl rfl y m
    exact mk_one cn w040329 w648164 it w537118 el c d1 m d2
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    obtain ⟨d, v, w674330, w399631, w514551, w532452, w760360⟩ := p.v308409 cn w648164 it w537118
    exact ⟨v, ⟨d, w674330, w399631, w514551, w532452⟩, fun N a => w545402.2 (by rw [map_mul, map_one, w760360 N a])⟩
  · rintro _ _ _ _ _ u v ⟨c, rfl, rfl, rfl, p⟩ ⟨d, rfl, t, rfl, q⟩
    exact p.mul w648164 q t
  · rintro M _ _ _ u a b ⟨c, rfl, rfl, rfl, p⟩
    have a' := mul_pos n1 a
    have b' := b.mul_left N₁
    obtain ⟨A₀, -, r₀, -⟩ := w692049 M a b p
    obtain ⟨A, β, r, t⟩ := w692049 _ a' b' p
    refine ⟨A₀, ((isUnit_iff_isUnit_det _).1 (r₀.det cn w648164 it w537118 a b (one_mem _))).ne_zero, fun x m => ?_⟩
    have o := one_mem (D.w499190 3)
    obtain ⟨d, d1, d2, d3, w485701⟩ := move w648164 it w384715 w925231 p.w403562 (tt (w001776 _ (mul_pos (n0 0) three_pos) _ (w020316 _ p.fix _ (.inl rfl))))
      (ι := Fin (Y.r M) ⊕ Option ι × Fin (Y.r (N₁ * M))) (Sum.elim (fun _ => Y.w M) fun _ => Y.w (N₁ * M))
      (Sum.elim (fun l x => ((1 : w427199 _ ℂ) *ᵥ w356495 Y M 1 x) l) fun l x => ((1 : w427199 _ ℂ) *ᵥ w356495 Y _ (l.1.elim 1 γ) x) l.2)
      (Sum.elim (fun l x => (A₀ *ᵥ w356495 Y M 1 x) l) fun l x => (A *ᵥ w356495 Y _ (l.1.elim 1 β) x) l.2) (by
        rintro (l | ⟨_ | i, l⟩)
        · exact ⟨(Y.bs M a b).1, (w357546 w537118 a b o 1 l).1, (w400646.v857391 cn w537118 w899098 a (w357546 w537118 a b o _ l) o).2, r₀ l⟩
        · exact ⟨(Y.bs _ a' b').1, (w357546 w537118 a' b' o 1 l).1, (w400646.v857391 cn w537118 w899098 a' (w357546 w537118 a' b' o _ l) o).2, r l⟩
        · exact ⟨(Y.bs _ a' b').1, (w357546 w537118 a' b' (w674276 i) 1 l).1, (w400646.v857391 cn w537118 w899098 a' (w357546 w537118 a' b' (t i).1 _ l) o).2, (t i).2.2 l⟩) m
    obtain ⟨c₁, v₁, p1, p2, w042049, -⟩ := w870515 3 _ three_pos dvd_rfl p.fix x m
    obtain ⟨δ, e1, e2⟩ := v758432 w648164 d3 c₁.ok.2.1 (by rw [d1, d2, ← p1, ← p2]; exact w746218 w648164 w042049.w403562)
    obtain ⟨n, w570428, w074350, w809400, w888237⟩ := mk_one (K := K) (Y := Y) (ζ := ζ 3) (u := fun _ => δ.1) cn w040329 w648164 it w537118 el c e1 c₁.ok.2.1
      fun _ _ => w545402.2 rfl
    obtain ⟨j, w630743, w367541, w030712, w437510⟩ := w042049.mul w648164 w888237 w074350
    replace w630743 : j.σ = c.σ := by rw [w630743, w570428, p1]; rfl
    replace w030712 : d.y' = j.y' := e2.trans (w030712.trans w809400).symm
    have k := fun {f g} => w118672 (f := f) (g := g) cn w648164 c2 un he w437510.w403562 d3 (d1.trans w630743.symm) (d2.trans (w367541.trans p2).symm) w030712
      (Y.bs _ a' b').1
    have q := w545402.1 (w824036 M a b p w437510 A β (fun l => k (w485701 (.inr (none, l)))) fun i => ⟨(t i).1, (t i).2, fun l => k (w485701 (.inr (some i, l)))⟩)
    refine ⟨⟨_, _, ⟨j, w630743, w367541.trans p2, rfl, w437510⟩, w545402.2 q.symm⟩, ?_⟩
    rintro _ v ⟨i, w674330, w399631, rfl, w514551⟩ w532452
    obtain ⟨s, s0, s1⟩ := w616915 M a b (w674330.trans w630743.symm) (w399631.trans (w367541.trans p2).symm) w437510 w514551 (w545402.2 ((w545402.1 w532452).trans q))
    have := w746218 w648164 (θ := fun x => (1 : w427199 _ ℂ) *ᵥ w356495 Y M 1 x) (θ' := fun x => A₀ *ᵥ w356495 Y M 1 x) fun l => w485701 (.inl l)
    simp only [one_mulVec, w178256 cn a b (one_mem _) d.ok.1, w178256 cn a b (one_mem _) d.ok.2.1] at this
    rw [d1, d2, w030712] at this
    exact w161263 (w000367 this) ⟨s, s0, by rw [s1, mulVec_smul]⟩
  · rintro _ _ _ u ⟨c, rfl, rfl, rfl, p⟩
    exact ⟨p.fix, c, rfl, rfl, rfl, p.w403562⟩
omit cn w040329 w648164 it w537118 c2 un w899098 in
theorem v599583 (ch : w599659) (h : w742610) : w838718 := fun D => (ch D).elim fun K => (h D K).elim fun C _ => ⟨C⟩

end w707307
end w581521.w240050
