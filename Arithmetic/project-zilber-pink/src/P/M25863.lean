import P.M77307
import P.M86607
import P.M91968
import P.M35107
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open IsNilpotent (exp)
section
variable {n : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] {r s : ℝ} {A B : w427199 n F}
end
section
variable {p n : ℕ}
variable {D : w063846} [Fact p.Prime]
end
theorem w740623 (grp : w843167) (w857745 : w156485) (red : w450873) (rat : w982080) (w546767 : w243450) : w458808 := fun D C g w996693 => by
  obtain ⟨c1, h1, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, w857745⟩ := w857745 D C g w996693
  obtain ⟨w915672, -, red⟩ := red D C g w996693
  obtain ⟨w905775, -, rat⟩ := rat D C g w996693
  obtain ⟨w383179, -, w546767⟩ := w546767 D C g w996693
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + 3, by omega, fun p _ e eg hc P b γ bs q => by_contra fun w131407 => ?_⟩
  obtain ⟨-, sub, -, -, tau⟩ := grp p e eg (by omega)
  replace w857745 := fun a h => w642197 ((w857745 p e eg (by omega)).2 a h).1 q
  have w042049 : 3 < p := by omega
  have w513058 := bs.2.2.2.1
  have u : (w825663 D.L ℚ).det ≠ 0 := L.w084195 D.mem
  obtain ⟨s, z, h, w630743, w367541, w110838, e1, w456038, w475049, w030712, w437510, -⟩ := w642910 u (w857745 γ w513058.1)
  obtain ⟨τ, w565506, w381718, w106333⟩ := tau q h w630743
  obtain ⟨w674330, w601411⟩ := K.w690378 w042049 (sub w565506)
  have w399631 : ∀ j : ℕ, τ ^ j * τ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute τ τ⁻¹ from w674330.trans (mul_eq_one_comm.1 w674330).symm).mul_pow, w674330, one_pow]
  have w514551 : ∀ j : ℕ, γ ^ j * γ⁻¹ ^ j = 1 := fun j => by
    rw [← (show Commute γ γ⁻¹ from (K.w282462 w042049 w513058.1).trans (K.w994853 w042049 w513058.1).symm).mul_pow, K.w282462 w042049 w513058.1, one_pow]
  obtain ⟨l, w702372, l1, w963207⟩ : ∃ l : ℚ_[q.1.1], l ≠ 0 ∧ ‖l‖ < 1 ∧ w122193 q τ *ᵥ z = l • z := by
    have h0 : (q.1.1 : ℚ_[q.1.1]) ≠ 0 := Nat.cast_ne_zero.2 q.1.2.ne_zero
    exact ⟨_, zpow_ne_zero _ h0, (norm_zpow _ _).trans_lt (zpow_lt_one₀ (norm_pos_iff.2 h0) Padic.norm_p_lt_one (by omega)),
      w106333 z 2 (by exact_mod_cast w367541)⟩
  have w456441 : ∀ j : ℕ, w122193 q (τ ^ j) *ᵥ z = l ^ j • z := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, ← mulVec_mulVec, w963207, mulVec_smul, ih, smul_smul, pow_succ']
  have w066012 : Commute (w122193 q τ) s := w306400 w630743 fun i x a => by
    have : ad D.L _ h *ᵥ s *ᵥ x = (i : ℚ_[q.1.1]) • s *ᵥ x := by rw [mulVec_mulVec, ← w456038.eq, ← mulVec_mulVec, a, mulVec_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, show w122193 q τ *ᵥ x = _ from w106333 x i a, show w122193 q τ *ᵥ s *ᵥ x = _ from w106333 _ i this,
      mulVec_smul]
  have w778853 : ∀ t t' : ℚ_[q.1.1], exp (t • ad D.L _ z) * exp (t' • ad D.L _ z) = exp ((t + t') • ad D.L _ z) := fun t t' => by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left t).smul_right t') (w110838.smul t) (w110838.smul t')]
  have w468464 : ∀ k : ℕ, w122193 q (γ ^ k) = s ^ k * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) := fun k => by
    rw [map_pow, e1, (w476069.w473444.w449977 w475049).mul_pow]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, ← w778853, one_smul]
  have w441309 : ∀ j k : ℕ, w122193 q (τ ^ j * γ ^ k * τ⁻¹ ^ j) = w122193 q (γ ^ k) * exp ((k * l ^ j - k) • ad D.L _ z) := fun j k => by
    have : w122193 q (τ ^ j) * exp ((k : ℚ_[q.1.1]) • ad D.L _ z) = exp ((k * l ^ j) • ad D.L _ z) * w122193 q (τ ^ j) :=
      w338308.w144029 (by rw [Matrix.mul_smul, (w857745 _ (w905408 (sub w565506) j)).2, w456441, L.w758509, mul_smul, Matrix.smul_mul (k : ℚ_[q.1.1])])
        (w110838.smul _) (w110838.smul _)
    rw [map_mul, map_mul, w468464, ← Matrix.mul_assoc, show w122193 q (τ ^ j) * s ^ k = s ^ k * w122193 q (τ ^ j) from
      map_pow (w122193 q) τ j ▸ (w066012.pow_pow j k).eq, Matrix.mul_assoc (s ^ k), this, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, w399631,
      map_one, Matrix.mul_one, Matrix.mul_assoc, w778853, add_sub_cancel]
  obtain ⟨r, w575353, hr⟩ := w732264 w110838
  obtain ⟨m, hm⟩ := small q.1.1 r
  have w807418 : ∀ j k : ℕ, w541669 (q.1.1 ^ m) (τ ^ j * γ ^ k * τ⁻¹ ^ j) := fun j k => by
    have e2 : τ ^ j * γ ^ k * τ⁻¹ ^ j * (τ ^ j * γ⁻¹ ^ k * τ⁻¹ ^ j) = 1 :=
      (map_mul (w391106 (w399631 j) (mul_eq_one_comm.1 (w399631 j))) _ _).symm.trans (by rw [w514551, map_one])
    refine w429272 (pow_pos q.1.2.pos m) e2 fun q' => ?_
    have w747348 := w958044.1 ((w367226 w513058 q').1.pow k)
    have w583709 := w958044.1 ((w367226 w513058 q').2.pow k)
    by_cases a : q' = q
    · subst a
      have t1 : ‖(k * l ^ j - k : ℚ_[q'.1.1])‖ ≤ 1 := (w312257 _ _).trans (max_le
        ((norm_mul _ _).trans_le (mul_le_one₀ (w968726 _ k) (norm_nonneg _) ((norm_pow _ _).trans_le
          (pow_le_one₀ (norm_nonneg _) l1.le)))) (w968726 _ k))
      have w694113 := congrArg (w122193 q') e2
      rw [map_mul, map_one, w441309] at w694113
      rw [w441309, ← left_inv_eq_right_inv (b := exp (-(k * l ^ j - k) • ad D.L _ z) * w122193 q' (γ⁻¹ ^ k)) (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (w122193 q' _), ← map_mul, mul_eq_one_comm.1 (w514551 k), map_one, Matrix.one_mul, w778853,
          neg_add_cancel, zero_smul, IsNilpotent.exp_zero]) w694113]
      exact ⟨fun a b => ((w747348.mul (hr _ t1) one_pos.le w575353).smul _ a b).trans (by rwa [one_mul]),
        fun a b => (((hr _ ((norm_neg _).trans_le t1)).mul w583709 w575353 one_pos.le).smul _ a b).trans (by rwa [mul_one])⟩
    · have t1 : w122193 q' τ = 1 := w381718 q' a
      have t2 : w122193 q' τ⁻¹ = 1 := by rw [← Matrix.one_mul (w122193 q' _), ← t1, ← map_mul, w674330, map_one, t1]
      simp only [map_mul, map_pow (w122193 q') τ, map_pow (w122193 q') τ⁻¹, t1, t2, one_pow, Matrix.one_mul, Matrix.mul_one]
      exact ⟨w287349 w747348 _, w287349 w583709 _⟩
  obtain ⟨B, w546767⟩ := w546767 p e eg (by omega) (q.1.1 ^ m) 3 1
  obtain ⟨i, -, j, -, ne, κ, w525533, w305028, w449444, -⟩ := w546767 γ 1 ℕ (Finset.range (B + 1)) (fun _ => P) (fun j => τ⁻¹ ^ j)
    ⟨three_pos, dvd_rfl, K.w915672 w042049⟩ (by simp) (K.w676386 K.w290344) fun i _ => ⟨(rat p e eg (by omega) P b γ bs).1,
      by rw [w560685]; exact ((red p e eg (by omega)).1 P bs.v014755).1, w905408 w601411 i, fun k => by rw [inv_eq_left_inv (w399631 i)]; exact w807418 i k,
      by rw [inv_eq_left_inv (w399631 i), Matrix.mul_one, w399631]; exact w760441 w042049 K.w932978⟩
  have f := congrArg (fun x => ‖w122193 q (τ ^ i) *ᵥ x‖) (w338237 u (w857745 _ (sub w305028)) (w437510 _ (Commute.map w449444 (w122193 q))))
  simp only [inv_eq_left_inv (w399631 j)] at f
  rw [mulVec_mulVec, ← map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w399631, Matrix.one_mul, map_mul, ← mulVec_mulVec,
    w413114.v939934 (w958044.1 (w367226 w525533 q).1) (w958044.1 (w367226 w525533 q).2) (by rw [← map_mul, K.w994853 w042049 w525533.1, map_one]), w456441, w456441, norm_smul,
    norm_smul, norm_pow, norm_pow] at f
  exact ne (pow_right_injective₀ (norm_pos_iff.2 w702372) l1.ne (mul_right_cancel₀ (norm_ne_zero_iff.2 (mt w030712 w131407)) f)).symm
section
variable {p : ℕ} {e : Loc p} {b h : w427199 e.s.N e.K}
end
theorem w664426 (para : w660847) (w045498 : w072480) (grp : w843167) (red : w450873) (w042884 : w030203) (w165869 : w507043) (rat : w982080) (w546767 : w419137) : w546799 :=
    fun D C g w996693 => by
  obtain ⟨c0, -, para⟩ := para g.tow681938
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, red⟩ := red D C g w996693
  obtain ⟨w915672, -, w042884⟩ := w042884 D C g w996693
  obtain ⟨w905775, -, w165869⟩ := w165869 D C g w996693
  obtain ⟨w383179, -, rat⟩ := rat D C g w996693
  obtain ⟨w550517, -, w546767⟩ := w546767 D C g w996693
  obtain ⟨w548892, -, w045498⟩ := w045498 D C g w996693
  refine ⟨c0 + c1 + c2 + w915672 + w905775 + w383179 + w550517 + w548892 + 3, by omega, fun p _ e eg hc P b γ bs => ?_⟩
  obtain ⟨gp, sub, w807418, -⟩ := grp p e eg (by omega)
  have gi := gp _ (.inl (.inr rfl))
  obtain ⟨-, r2, -⟩ := red p e eg (by omega)
  obtain ⟨n1, w570428⟩ := w042884 p e eg (by omega)
  obtain ⟨Y, w045498⟩ := w045498 p e eg (by omega)
  replace rat := (rat p e eg (by omega) P b γ bs).2.1
  replace w165869 := w165869 p e eg (by omega) 1
  rw [pow_one, pow_one] at w165869
  obtain ⟨-, ⟨h₀, -, -, -, m0⟩, σb, w513058, w391106, wn⟩ := bs
  have w042049 : 3 < p := by omega
  have σ := e.hH.1
  have hγ := w892388 (e := e) w513058
  have w419095 : ∀ {P Q : w300491 e}, w625294 P Q → w625294 Q P := fun a => (n1 _ _ a).1
  have tr : ∀ {P Q T : w300491 e}, w625294 P Q → w625294 Q T → w625294 P T := fun a b => (n1 _ _ a).2.1 _ (.inl b)
  have hk : ∀ {P Q : w300491 e} {η}, η ∈ e.w611110 → w625294 P Q → w625294 (P.v475459 η) (Q.v475459 η) := fun m a => (n1 _ _ a).2.2.1 _ m
  have fr : ∀ {P Q : w300491 e} g, w625294 P Q → w625294 (P.v099498 g) (Q.v099498 g) := fun g a => (n1 _ _ a).2.2.2.1 g
  suffices ∀ η j, v568754 P η j → η * γ = γ * η → ∀ x, x = b ∨ x = j → w744042 x from
    ⟨this 1 1 ⟨gi.1, one_mem _, by rw [w560685, w819142]; exact (w570428 _ _ _ m0).1⟩ (by simp) b (.inl rfl),
      fun η j pp => this η j pp.1 pp.2.1 j (.inr rfl)⟩
  intro η j s k x hx
  obtain ⟨w215264, w266638, w555825, -⟩ := (rat η j s).2 k
  have w040329 : ∀ g, Commute g b → Commute g j → Commute g x := fun g a a' => hx.elim (· ▸ a) (· ▸ a')
  have w279451 := w040329 b (.refl b) w555825.symm
  by_contra w131407
  obtain ⟨h, hh⟩ := para p e.toLoc (congrArg w837581.tow681938 eg) (by omega) x b j (hx.elim (· ▸ (w371469 wn).1) (· ▸ s.2.1))
    (hx.elim (· ▸ σb) (· ▸ w266638)) σb w266638 w279451 (w040329 j w555825 (.refl j)) (w371469 wn).2 w215264 w131407
  choose N hN using fun i => w287280 (h₀⁻¹ * h i)
  choose Q y using fun i => w045498.ex (N i) P h₀ b (h i) m0 (hh i).2.1 (hN i)
  choose h' w246276 s1 using fun i => w045498.mk' _ _ _ _ _ _ m0 (y i)
  choose Q' w729349 using fun i => (w246276 i).2.elim fun _ a => a.elim fun _ a => (w165869 (Q i)).1 _ _ _ a.1
  have fx : ∀ i, w625294 (Q' i) ((Q i).v475459 γ) := fun i => w045498.uniq _ _ _ _ _ _ _ (w045498.w391106 _ _ _ _ _ _ (y i) w391106 (w729349 i))
    (w045498.hk _ _ _ _ γ hγ (y i)) (hk hγ (w570428 _ _ _ m0).1) ⟨1, one_mem _, by rw [(hh i).1, Matrix.mul_one]⟩
  have st : ∀ i, w625294 ((Q i).v475459 η) ((Q i).v099498 j) := fun i => w045498.uniq _ _ _ _ _ _ _ (w045498.hk _ _ _ _ η s.1 (y i))
    (w045498.fr _ _ _ _ j s.2.1 (y i)) s.2.2 (hh i).2.2.1
  have w001209 : ∀ i, w146112 (Q i) γ := fun i => by
    obtain ⟨_, _, _, _, -, -, -, y', u, u', E, m, l, q⟩ := w729349 i
    exact ⟨w513058.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 ((r2 _ _).2 (fx i).1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  obtain ⟨M, hM⟩ := (w807418 η (sub s.1)).1
  obtain ⟨i, -, i', -, ne, κ, -, w525533, w607539, w017321, w711478⟩ := w546767 p e eg (by omega) 3 M γ η ℕ (Finset.range ((3 * M * p) ^ w550517 + 1)) Q
    (fun _ => 1) ⟨three_pos, dvd_rfl, K.w915672 w042049⟩ (by simp) (sub s.1) fun i _ => ⟨w001209 i, ((r2 _ _).2 ((st i).1.v761929 (Q i).E)).1,
      sub gi.1, by rw [inv_one, Matrix.one_mul, Matrix.mul_one]; exact w760441 w042049 w513058,
      by rwa [inv_one, Matrix.one_mul, Matrix.mul_one]⟩
  generalize 1 * κ * (1 : w427199 D.n (w119390 p))⁻¹ = κ at w525533 w607539 w017321 w711478
  have ex : ∀ a ∈ e.w611110, v035323 ((Q i).v475459 a) (Q i') → ∃! g, g ∈ w476069.G e.H ⊤ ⊤ ∧ w625294 ((Q i).v475459 a) ((Q i').v099498 g) := fun a m r =>
    let ⟨_, m', _⟩ := (w570428 _ _ _ (w246276 i)).2.2.1 a m
    ((w570428 _ _ _ m').2.2.2.2.1 _ _ _ (w246276 i')).2 r
  obtain ⟨g, ⟨g1, g2⟩, w731638⟩ := ex κ w525533 w711478
  obtain ⟨h3, w894543, w624511⟩ := (w570428 _ _ _ (w246276 i)).2.2.1 κ w525533
  obtain ⟨e1, w886459⟩ := ((w570428 _ _ _ w894543).2.2.2.2.1 _ _ _ ((w570428 _ _ _ (w246276 i')).2.2.2.1 g g1)).1 g2
  have w620125 : g.map e.σ = g := by
    have a := (((w165869 _).2 _ (((w165869 _).2 _ (w729349 i)).2.1 κ w525533)).1 _ _ (((w165869 _).2 _ (w729349 i')).2.2.1 g)).2.2 g2
    have a' := hk (gi.2 _ hγ).2.1 (tr (tr (w419095 (hk w525533 (fx i))) a) (fr _ (fx i')))
    rw [w734951, w734951, ← Matrix.mul_assoc, ← w607539, Matrix.mul_assoc, K.w282462 w042049 w513058.1, Matrix.mul_one,
      show (((Q i').v475459 γ).v099498 _).v475459 γ⁻¹ = (((Q i').v475459 γ).v475459 γ⁻¹).v099498 _ from rfl, w734951, K.w282462 w042049 w513058.1, w560685] at a'
    exact w731638 _ ⟨w303071 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) g1, a'⟩
  have gj : Commute g j := by
    have a := tr (hk s.1 g2) (fr g (st i'))
    have a' := tr (hk w525533 (st i)) (fr j g2)
    rw [w734951, w943848] at a a'
    rw [← w017321] at a'
    exact (ex _ ((gi.2 _ w525533).2.2 _ s.1) (a.1.v761929 (Q i').E)).unique ⟨mul_mem g1 s.2.1, a⟩ ⟨mul_mem s.2.1 g1, a'⟩
  have w507285 := w040329 g (((congrArg (· * g) e1).trans (by rw [w620125, Matrix.mul_assoc, (w790433 σ g1).2.2, Matrix.mul_one])).symm) gj
  have bN := fun N => pow_mem (w371469 wn).1 N
  have w407511 := ((((s1 i).trans w624511).trans w886459).trans ((s1 i').symm.left g)).left (b ^ N i)⁻¹
  rw [w278760 σb (hh i).1, w278760 σb (hh i').1, ← Matrix.mul_assoc, (w790433 σ (bN _)).2.2, Matrix.one_mul, ← Matrix.mul_assoc g,
    ← Matrix.mul_assoc] at w407511
  have t1 := mul_mem (w790433 σ (bN (N i))).1 (mul_mem g1 (bN (N i')))
  have t2 : ((b ^ N i)⁻¹ * (g * b ^ N i')).map e.σ = (b ^ N i)⁻¹ * (g * b ^ N i') := by
    rw [Matrix.map_mul, Matrix.map_mul, w620125, w813135 σb, w674928 (w493476 σ (bN _)) (w813135 σb _)]
  have w823203 := (w665366 (w493476 σ (bN (N i))) (w279451.pow_left _)).mul_left (w507285.mul_left (w279451.pow_left (N i')))
  rcases ne.lt_or_gt with lt | lt
  · exact (hh i).2.2.2 i' lt _ t1 t2 w823203 w407511
  · have := (w407511.left ((b ^ N i)⁻¹ * (g * b ^ N i'))⁻¹).symm
    rw [← Matrix.mul_assoc, (w790433 σ t1).2.2, Matrix.one_mul] at this
    exact (hh i').2.2.2 i lt _ (w790433 σ t1).1 (w674928 (w493476 σ t1) t2) (w665366 (w493476 σ t1) w823203) this
end w581521.w380013
