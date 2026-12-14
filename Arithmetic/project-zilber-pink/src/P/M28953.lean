import P.M16787
import P.M80325

set_option autoImplicit false
noncomputable section
namespace w581521.w030224.X
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304 w581521.L w581521.w882884.w915899
open w933418 (v921748 w940399 Eqv v261831 w277309 v083616)

theorem w900886 {F : ℕ → ℕ} {𝒮 : w911996} (w779923 : w399838.w265480 F) (w207706 : w234091.w931733) (w389817 : w343389) (w292208 : w558234) (w915672 : w815129) (w791763 : w399838.M.w343389 F) (nb : w399838.M.w375998 F)
    (tor : w399838.M.w804198 F) : w399838.M.v508713 (w399838.w733626 F) 𝒮 := fun D 𝔱 ρ C M T o m R w398963 w476996 => by
  classical
  have one := w398963.1
  have is := w476996.is
  obtain ⟨sd, -, w797567, -⟩ := w476996.sz
  obtain ⟨M0, w654583, w202300⟩ := id w797567
  have w109547 := one.2.1
  obtain ⟨E, E', t, i, w770846, w082116, w038366, dg⟩ := w748516 ρ
  have w191678 := dg _ _ ρ.w481399.2.2
  have dq : ∀ {S : Subring ℂ} {X : w427199 D.n ℂ} {l : _ → ℂ}, v327689 S E → v327689 S E' → (∀ j, X *ᵥ ρ.e j = l j • ρ.e j) → v327689 S X → ∀ j, l j ∈ S :=
    fun a a' e h j => t.apply_symm_apply j ▸ (w833227 i a a').1 (dg _ _ e ▸ h) (t.symm j)
  have := w779923.v157470 sd.1
  have n0 : D.n ≤ R := sd.2.1.1
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le n0
  have w392112 : ∀ x y, w399838.w123946 R (E x y) := fun x y => w038366 x y ▸ w398963.2.2.1 _ (x, ())
  have w427734 := w779923.w543616 w392112 i nn
  have w537118 : ∀ σ, w399838.w123946 (F (F (F R))) (ρ.a σ) := fun σ => by
    have := w779923.w471523 (w779923.w471523 w427734 (E' := v083616 (w277309 ρ.ω)) (fun x y => (w399838.M.w718058 (w398963.2.2.2 x y)).up) (by omega)) (fun x y => (w392112 x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [w555943, w191678, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  have mv : ∀ {p} {v : v921748 p} {b z}, p.Prime → w399838.w123946 b z → b < p → z ∈ v.V := fun hp h o => w399838.M.w152416 h _ hp o _ (v921748.lt _)
  have fr : ∀ p (v : v921748 p), p.Prime → w399838.w733626 F R < p → (M < p ∧ v327689 v.V.toSubring E ∧ v327689 v.V.toSubring E') ∧ (w825663 D.L ℂ).det⁻¹ ∈ v.V ∧
      ∀ σ δ, v261831 v 𝔱 M (ρ.e (σ, 1)) δ → δ ∈ ρ.H v.V p M σ := fun p v hp l => ⟨⟨by omega, fun x y => mv hp (w392112 x y) (by omega),
    fun x y => mv hp (w427734 x y) (by omega)⟩, mv hp (w399838.w060607.w128281 (w779923.w433939 (w399838.M.w653954 w779923 sd) (by omega))) (by omega), fun σ δ h => by
      simpa using (nb D 𝔱 ρ M R sd w398963 w797567 p hp (by omega) _ v.lt σ).2 v.lt 1 1 1 δ (Nat.coprime_one_left p) (w089934 one_pos) (mul_one 1)
        (.one_left _) (by simpa using h)⟩
  obtain ⟨ν, nu⟩ : ∃ ν : T.G →* w427199 D.n ℂ, ∀ g, ν g = v083616 (o.mat g) := ⟨(Rat.castHom ℂ).mapMatrix.toMonoidHom.comp o.mat, fun _ => rfl⟩
  choose d₀ hk using fun g => (o.inj.2 _).1 ⟨g, rfl⟩
  have m768693 : ∀ g, o.mat g⁻¹ = (o.mat g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have lv : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.w499190 M, o.mat g = w277309 γ.1 := fun g => by simpa using is.w499190 g
  have ex : ∀ s ∈ w430843 '' (D.w499190 M : Set (w473129 D.n)), ∃ g ∈ m.Γ, ν g = v083616 s := by
    rintro _ ⟨γ, h, rfl⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, w316940 h⟩
    exact ⟨g, (lv g).2 ⟨γ, h, e⟩, (nu g).trans (congrArg v083616 e)⟩
  have ΓK : ∀ S, m.Γ ≤ K ν S := fun S =>
    have : ∀ g ∈ m.Γ, v327689 S (ν g) := fun g h => by obtain ⟨γ, -, e⟩ := (lv g).1 h; rw [nu, e]; exact w446092 _
    fun g h => ⟨this g h, this _ (inv_mem h)⟩
  have op : ∀ S (c : ℕ), 0 < c → m.Γ ⊓ J ν S c ∈ T.Op := fun S c c0 => (o.op _).2 ⟨M * c, mul_pos M0 c0, fun g γ h e => by
    obtain ⟨a, b⟩ := ((w229411 D _).1 γ).1 h
    have q := (lv g).2 ⟨γ, Subgroup.subset_closure ⟨a, w234091.w825642 (dvd_mul_right _ _) b⟩, e⟩
    choose Y z using w234091.w825642 (dvd_mul_left c M) b
    refine ⟨q, ΓK S q, _, w446092 (of Y), ?_⟩
    rw [nu, e, w555943, w555943, ← sub_eq_iff_eq_add']
    ext x y
    simpa [one_apply] using congrArg (Int.cast : ℤ → ℂ) (z x y)⟩
  have w962180 : ∀ S c, c ∈ S → ((m.Γ ⊓ J ν S c).subgroupOf m.Γ).Normal := fun S c h =>
    ⟨fun a b g => ⟨(g * a * g⁻¹).2, w073691 h (ΓK S g.2) b.2⟩⟩
  have w496529 : ∀ {p} {v : v921748 p} {g}, (w825663 D.L ℂ).det⁻¹ ∈ v.V → v327689 v.V.toSubring (v083616 (o.mat g)) → g ∈ K ν v.V.toSubring :=
    fun k h => ⟨nu _ ▸ h, by rw [nu, m768693]; exact w786746 k (hk _) h⟩
  let Z : Subgroup T.G := ⟨⟨⟨{g | Commute (o.mat g) (w277309 ρ.ω)}, fun a b => by simpa using Commute.mul_left a b⟩, by simp⟩,
    fun {g} a => show Commute _ _ from m768693 g ▸ w223749 (hk g) a⟩
  let Y : Subgroup T.G := ⟨⟨⟨{g | ∀ a ∈ 𝔱, o.mat g *ᵥ a = a}, fun a b x h => by rw [map_mul, ← mulVec_mulVec, b x h, a x h]⟩, by simp⟩,
    fun {g} a x h => by conv_lhs => rw [← a x h, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]⟩
  have w857491 : ∀ {g} {l : _ → ℂ}, (∀ j, v083616 (o.mat g) *ᵥ ρ.e j = l j • ρ.e j) → ∀ N j, v083616 (o.mat (g ^ N)) *ᵥ ρ.e j = l j ^ N • ρ.e j :=
    fun e N j => by rw [← nu, map_pow, nu]; exact w017158 (e j) N
  intro r hr w072722 W lw _ w169351
  obtain ⟨w, rfl⟩ : ∃ w : v921748 r, w.V = W := ⟨⟨W, lw⟩, rfl⟩
  have tr : ∀ h, w189078 𝔱 h → ∃ δ, v261831 w 𝔱 M h δ :=
    tor D _ 𝔱 M R ⟨sd, one.1, sd.2.2, w398963.2.1⟩ M0 w202300 r hr (by omega) _ lw lw (w399838.M.w022247 w169351 (by omega))
  obtain ⟨⟨w224354, b, b'⟩, w595371, w710985⟩ := fr r w hr w072722
  have c0 := m.op.2 _ (op w.V.toSubring r hr.pos)
  have c1 : (m.Γ ⊓ J ν w.V.toSubring r).relIndex m.Γ ≤ r ^ (D.n * D.n) := by
    have := Fact.mk hr
    choose γ _ e using fun g : m.Γ => (lv g).1 g.2
    refine (Nat.card_le_card_of_injective (fun q (x : Fin D.n × Fin D.n) => (((γ q.out).1 x.1 x.2 : ℤ) : ZMod r)) fun q q' h =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ?_)).trans_eq (by simp)
    choose Y z using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h (x, y))
    have f : ν q'.out = ν q.out + (r : ℂ) • v083616 (w277309 (of Y)) := by
      rw [nu, nu, e, e, w555943, w555943, w555943, ← sub_eq_iff_eq_add']
      ext x y
      simpa using congrArg (Int.cast : ℤ → ℂ) (z x y)
    exact ⟨(q.out⁻¹ * q'.out).2, ΓK _ (q.out⁻¹ * q'.out).2, _, (ΓK _ q.out.2).2.mul (w446092 (of Y)), show ν (q.out.1⁻¹ * q'.out.1) = _ by
      rw [map_mul, f, mul_add, ← map_mul, inv_mul_cancel, map_one, mul_smul_comm]⟩
  refine w399838.M.w423463 (w399838.M.w736680 (w399838.M.w523889 (w399838.w733626 F r))) (fun p v hp pl δ Δ hΔ hδ => ?_) le_rfl
  have := w779923.v157470 (R := r) (show 65536 ≤ r by omega)
  have := w779923.mul R n0 n0
  have := w779923.pow r (a := r) (c := D.n * D.n)
  have pr : r < p := by omega
  have pc := c1.trans_lt (show _ < p by omega)
  obtain ⟨⟨pM, a, a'⟩, k, w816026⟩ := fr p v hp (by omega)
  have u := fun σ τ => mv (v := v) hp (w399838.w060607.w128281 (w779923.w392811 (w537118 σ) (w537118 τ))) (by omega)
  have sp : ∀ j (A B : w427199 D.n ℂ), (∀ s ∈ w430843 '' (D.w499190 M : Set (w473129 D.n)), v327689 v.V.toSubring (A * v083616 s * B)) →
      v327689 v.V.toSubring (A * v083616 (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := w791763 D M R sd w797567 w109547 j
    rw [q, show v083616 (∑ γ ∈ S, c γ • w430843 γ) = ∑ γ ∈ S, (c γ : ℂ) • v083616 (w430843 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv hp (w399838.M.w718058 (m γ w).2) (by omega)) x y
  have co := (Nat.coprime_primes hr hp).2 pr.ne
  have w335936 := (Nat.coprime_of_lt_prime M0.ne' pM hp).symm
  have w810203 := fun j => pow_mem (natCast_mem w.V.toSubring r) j
  have w899098 : ∀ j, v080436 m (m.Γ ⊓ J ν w.V.toSubring (r ^ j)) ∧ ¬ p ∣ (m.Γ ⊓ J ν w.V.toSubring (r ^ j)).relIndex m.Γ := fun j => by
    have q := op w.V.toSubring _ (pow_pos hr.pos j)
    rw [Nat.cast_pow] at q
    have := w962180 _ _ (natCast_mem w.V.toSubring r)
    exact ⟨⟨q, inf_le_left, w962180 _ _ (w810203 j)⟩, fun d => (hp.dvd_mul.1 (v498322 hp (w962180 _ _ (w810203 j)) (m.op.2 _ q) (fun γ h => ⟨pow_mem h _, by
      rw [pow_mul]; exact w042926 (((m.Γ ⊓ J ν w.V.toSubring r).subgroupOf m.Γ).pow_index_mem ⟨γ, h⟩).2 j⟩) d)).elim
        (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero c0) pc) fun d => Nat.not_dvd_of_pos_of_lt hr.pos pr (hp.dvd_of_dvd_pow d)⟩
  have w183690 : m.Γ ≤ Δ ⊓ Z := fun g h => by
    obtain ⟨γ, h, e⟩ := (lv g).1 h
    exact ⟨(hΔ g).2 (e ▸ ⟨⟨0, w316940 h⟩, w086039 ▸ w418969 (((w229411 D M).1 γ).1 h).2⟩), show Commute _ _ from
      e ▸ (w418333 ..).symm.trans ((congrArg w277309 (w489657 w207706 w654583 h ρ.w481399.2.1)).trans (w418333 ..))⟩
  have w236842 : ∀ η ∈ Δ ⊓ Z, ∃ j, v327689 w.V.toSubring ((r : ℂ) ^ j • ν η) ∧ v327689 w.V.toSubring ((r : ℂ) ^ j • ν η⁻¹) := fun η h =>
    ((hΔ η).1 h.1).1.imp fun j h => by rw [nu, nu, m768693, ← Nat.cast_pow]; exact ⟨w589679 h, w589679 (w991288 h)⟩
  have w610409 := fun i => w816026 _ _ (hδ i).1
  have w381662 := fun i => w717904 (v := w) hr co.symm (w610409 i).1
  have w148639 := fun i => w496529 w595371 ((w381662 i).le w454151)
  choose x hx x1 w838305 using fun i => w836235 ρ (w610409 i).1 (hδ i).1.2.1
  have lm : ∀ σ, ∀ η ∈ Δ ⊓ Z, ∀ β, w949582 ρ v σ (o.mat β) → w949582 ρ v σ (o.mat (η * β)) := fun σ η h β ⟨⟨d, c, e⟩, f, n⟩ => by
    obtain ⟨j, q⟩ := ((hΔ η).1 h.1).1
    have z := w496529 k ((w717904 hp (co.pow_left j) q).le w454151)
    refine ⟨⟨_, (co.pow_left j).mul_left c, by rw [map_mul, mul_assoc]; exact w138600 q e⟩, ?_,
      fun y => n (nu _ ▸ ((mul_mem_cancel_left z).1 (w496529 k y)).1)⟩
    rw [map_mul, w728465, ← mul_assoc, w287521 h.2, mul_assoc, ← nu η]; exact z.1.mul f
  have w168457 : ∀ {σ β}, β ∈ ρ.H v.V p M σ → w949582 ρ v σ β := fun h => ⟨⟨1, p.coprime_one_left, (one_mul p).symm ▸ h.1⟩, (w984563.1 h).2.2.2⟩
  have key : ∀ i β, o.mat β ∈ ρ.H v.V p M (ρ.J (Fin.cast o.can.2 i)) → ∀ η ∈ Δ ⊓ Z, ∀ j, ∃ γ ∈ m.Γ ⊓ J ν w.V.toSubring (r ^ j),
      β * (γ * η) * β⁻¹ ∈ Δ ⊓ Z := fun s β h η g j => by
    obtain ⟨S, w688233, s1, s2, w624511⟩ := w361913 ρ k w292208 w915672 i w191678 a a' u hp (hr.two_le.trans_lt pr).ne' (ρ.J (s.cast o.can.2))
    choose! y hy using fun s (h : ∃ β : T.G, w688233 (o.mat β) s) => h
    have q := w168457 (m768693 β ▸ w887911 k h)
    obtain ⟨γ, c, z⟩ := w902978 (P := K ν v.V.toSubring) (𝓗 := {β | w949582 ρ v _ (o.mat β)}) hp (fun β h => ⟨fun γ g => lm _ _ (w183690 g) β h,
      by_contra fun n => h.2.2 (w340727 k (hk β) fun j => sp j _ _ fun s c => by
        obtain ⟨g, c, e⟩ := ex s c
        rw [← e, ← m768693, ← nu, ← nu, ← map_mul, ← map_mul]
        exact (not_not.1 fun z => n ⟨g, c, z⟩).1)⟩) (Finset.card_image_le.trans s1) (fun β h =>
      let ⟨s, c, e⟩ := s2 _ h; ⟨_, Finset.mem_image_of_mem y c, w496529 k (by rw [map_mul, m768693]; exact w624511 _ _ s (hy s ⟨β, e⟩) e)⟩)
      (fun N n e => (hδ s).2 N ((T.up _ (op v.V.toSubring _ (mul_pos hp.pos hp.pos))).1 N fun γ g => (e γ g.1).2 fun β ⟨⟨d, c, f⟩, _⟩ => by
        simpa using (w227829 (η := β⁻¹) (g := γ) (one_mem _) (by rw [nu, m768693]; exact w496941 hp c (w991288 f))
          (by rw [inv_inv, nu]; exact w496941 hp c f) (by simpa using g.2)).1) n fun γ g g' => by
        have z := (e γ g').1 g _ (w168457 (w610409 s))
        obtain ⟨γ', c, f⟩ := (lv γ).1 g'
        have q := w108332 w207706 w654583 c (w610409 s)
        rw [← f, ← map_mul] at q
        obtain ⟨γ', c, f⟩ := w728312 hp w335936 (j := 1) (j' := 1) ((pow_one p).symm ▸ (w610409 s).1) ((pow_one p).symm ▸ q.1)
          (w104452 (w610409 s).2.1 (w136838 q.2.1)) (by rw [← m768693, ← map_mul, ← nu, ← mul_assoc]; exact z.1)
          (by rw [← m768693, ← map_mul, ← nu]; simpa [mul_assoc] using z.2)
        exact (lv _).2 ⟨γ', c, by rw [mul_assoc, map_mul, f, m768693, ← mul_assoc, w840396 (hk _), one_mul]⟩)
      (w899098 j).1.2.2 (w899098 j).2 _ q _ (lm _ _ g _ q)
    have g' := mul_mem (w183690 c.1) g
    refine ⟨γ, c, (hΔ _).2 ?_, Z.mul_mem (Z.mul_mem h.2.2.1 g'.2) (Z.inv_mem h.2.2.1)⟩
    rw [map_mul, map_mul, m768693]
    refine v036057 (v := v) hp w335936 hr h.1 ((hΔ _).1 g'.1) ?_
    rw [← m768693, ← map_mul, ← map_mul, ← nu]
    simpa only [inv_inv, mul_assoc] using z.1
  refine ⟨Δ ⊓ Z, inf_le_left, K ν w.V.toSubring, fun j => J ν w.V.toSubring (r ^ j), ⟨le_antisymm (fun g h => ?_) (le_inf w183690 (ΓK _)), w148639,
    ⟨antitone_nat_of_succ_le fun j => pow_succ (r : ℂ) j ▸ w449225 (natCast_mem _ r), fun j => ⟨fun _ h => h.1, fun _ k _ => w073691 (w810203 j) k⟩⟩,
    fun s η h => ⟨key s _ (w610409 s) η h, (key s _ (m768693 _ ▸ w887911 k (w610409 s)) η h 0).imp fun γ c => ⟨c.1.1, by simpa using c.2⟩⟩,
    fun η h j => let ⟨c, e, e'⟩ := w236842 η h; ⟨c + c + j, fun g q => w227829 (w810203 j) e e' (by rwa [← pow_add, ← pow_add])⟩, fun j => ?_,
    fun η h η' h' N w314287 => ?_, fun s N w314287 => by_contra fun n => ?_⟩, w899098⟩
  · obtain ⟨⟨j, q⟩, e⟩ := (hΔ g).1 h.1.1
    obtain ⟨γ, c, f⟩ := w728312 hr (Nat.coprime_of_lt_prime M0.ne' w224354 hr).symm (j := 0) (w089934 one_pos) q (w136838 e)
      (by rw [inv_one, one_mul, ← nu]; exact h.2.1) (by rw [mul_one, ← m768693, ← nu]; exact h.2.2)
    exact (lv g).2 ⟨γ, c, f.trans (one_mul _)⟩
  · choose N w314287 e using fun s => w194628 hr (w148639 s) (nu _ ▸ w381662 s)
    refine ⟨(∏ s, N s) * r ^ j, mul_pos (Finset.prod_pos fun s _ => w314287 s) (pow_pos hr.pos j), fun s => ?_⟩
    obtain ⟨c, f⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ s)
    rw [f, pow_mul, pow_mul]
    exact w042926 (pow_mem (e s) c) j
  · obtain ⟨c, c1, c2⟩ := w236842 η h
    obtain ⟨c', w915672, -⟩ := w236842 η' h'
    have w959722 := fun s j => pow_mem (dq w770846 w082116 (hx s) (w614842 _) j) N
    choose κ hκ using fun z : _ × _ × _ => w928543 hr w (w340002.inv_mem (w340002.sub_mem (w959722 z.1 z.2.1) (w959722 z.1 z.2.2)))
    refine ⟨∑ z, κ z + (c' + c), fun γ g s e q j l z => ?_⟩
    have off : ∀ y y', y ≠ y' → (E' * ν s * E) y y' ∈ w.V := fun y y' n => by
      have gen : ∀ {A : w427199 D.n ℂ} {l : _ → ℂ}, (∀ j, A *ᵥ ρ.e j = l j • ρ.e j) → l (t y) ≠ l (t y') →
          (E' * ν s * E) y y' = (l (t y) - l (t y'))⁻¹ * (E' * (A * ν s - ν s * A) * E) y y' := fun f n => by
        rw [dg _ _ f, mul_sub, sub_mul, Matrix.sub_apply, v510590 i, v054026 i, mul_comm _ (_ ∘ t <| y'), ← sub_mul]
        exact (inv_mul_cancel_left₀ (sub_ne_zero.2 n) _).symm
      by_cases f : (t y).1 = (t y').1
      · obtain ⟨j, f⟩ : ∃ j, x j (t y) ^ N ≠ x j (t y') ^ N := by_contra fun z => w147532 ρ w109547 _ _ (fun j => w857491 (hx j) (N * 2))
          (fun j => ⟨j.cast o.can.2.symm, fun c => w982252 ρ (hδ _).1 (hx _) (by omega)⟩) (t y).1 fun j c => (pow_mul _ _ _).trans
            (w881442 (f := fun c => x j ((t y).1, c) ^ N) (by simp [x1]) (by simp [← mul_pow, w838305]) (fun q => n (t.injective (Prod.ext f q)))
              ((not_not.1 (not_exists.1 z j)).trans (by rw [f])) c)
        obtain ⟨-, X, w087246, w105579⟩ := q j
        obtain ⟨c₀, w358612⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := κ) (fun _ _ => zero_le) (Finset.mem_univ (j, t y, t y')))
        have := mul_mem (hκ (j, t y, t y')) ((b'.mul ((w087246.mul (((w915672.mul (ΓK _ g).1).mul c1).mul (pow_mem (w148639 j) N).1)).smul (w810203 c₀))).mul b y y')
        rw [gen (w857491 (hx j) N) f, ← nu, ← map_mul, show δ j ^ N * s = δ j ^ N * s * (δ j ^ N)⁻¹ * s⁻¹ * (s * δ j ^ N) by group, map_mul, w105579,
          add_mul, one_mul, map_mul, add_sub_cancel_left, e, map_mul, map_mul, w358612]
        simp only [smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul] at this ⊢
        convert this using 1; ring
      · rw [gen ρ.w481399.2.2 (ρ.w481399.1.ne f), ← w555943, nu, ← w728465, ← w728465,
          (show Commute (o.mat s) _ from (e ▸ mul_mem (mul_mem h' (w183690 g)) h : s ∈ Δ ⊓ Z).2).eq]
        simp
    obtain ⟨y, hy, -⟩ := w836235 ρ (hk _) (Y.inv_mem (Y.pow_mem (x := δ j) (hδ j).1.2.1 l))
    refine (mul_mem_cancel_left (inv_mem (pow_mem (w148639 j) l))).1 (w496529 w595371 (w521273 i hr b b' (c := c + c) (fun y y' n => ?_) fun l' => ?_))
    · rw [map_mul, w728465, dg _ _ hy, v510590 i, ← nu]
      exact mul_mem (dq b b' hy (nu _ ▸ (pow_mem (w148639 j) l).2) _) (off y y' n)
    · have := (c2.mul (pow_mem z l').1).mul c1
      rwa [smul_mul_assoc, smul_mul_smul_comm, ← pow_add, ← map_mul, ← map_mul, conj_pow, mul_assoc, inv_mul_cancel_right,
        inv_mul_cancel_left, map_pow, nu] at this
  set σ := ρ.J (s.cast o.can.2)
  obtain ⟨_, h⟩ := tr _ (w217843 ρ σ)
  obtain ⟨τ, rfl⟩ := (o.inj.2 _).2 ⟨_, (w710985 _ _ h).1⟩
  have w527997 : τ ∈ Δ ⊓ Z := ⟨(hΔ _).2 ⟨h.1, h.2.2.1⟩, (w710985 _ _ h).2.2.1⟩
  obtain ⟨y, hy, -⟩ := w836235 ρ (hk τ) h.2.1
  have n := fun η h => (not_not.1 fun z => n ⟨η, h, z⟩).1
  have := w609929 (w389817 D M M0 w654583 w109547) (A := ν (δ s ^ N)) (h := ρ.e (σ, 1)) (fun z c => by
    obtain ⟨g, c, e⟩ := ex z c
    have q := w863670 i hr b b' (g := ν (g⁻¹ * δ s ^ N * g)) ((w082116.mul (nu _ ▸ w614842 _)).mul w770846) (fun j => w320615 ρ h hy (t j)) fun l =>
      ⟨_, _, n _ (mul_mem (pow_mem w527997 l) (w183690 (inv_mem c))), n _ (mul_mem (inv_mem (pow_mem w527997 l)) (w183690 (inv_mem c))), fun A f => by
        rw [f.trans ((nu _).trans (dg _ _ (w857491 hy l))).symm]
        simp only [← map_mul]
        exact ⟨congrArg ν (by group), congrArg ν (by group)⟩⟩
    have q' := (w320326 (hk (g⁻¹ * δ s ^ N * g))).w819044 (w233892 (hk _)) (ρ.e (σ, 1))
    rw [dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp), ← nu] at q'
    have q' := w304938 D.mem (q'.trans ((congrArg (· * v083616 (o.mat (g⁻¹ * δ s ^ N * g))⁻¹) q.eq).symm.trans (by
      rw [mul_assoc, nu, w233892 (hk _), mul_one]
      exact (dg _ (fun j => ((if σ = j.1 then 1 - (j.2.1 : ℤ) else 0 : ℤ) : ℂ)) fun j => (ρ.wt σ j).trans (by split_ifs <;> simp)).symm)))
    rw [← e]
    conv_rhs => rw [← q']
    rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]) (ρ.e (σ, 0))
  rw [w605519, ρ.wt, mulVec_neg, neg_inj, mulVec_smul, nu, w857491 (hx s)] at this
  exact w982252 ρ (hδ s).1 (hx s) w314287 zero_ne_one (smul_left_injective ℂ (ρ.e.ne_zero (σ, 0)) (by simpa using this))

end w581521.w030224.X
