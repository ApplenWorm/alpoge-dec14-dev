import P.M90633
import P.M63864
import P.M07028
import P.M72383

set_option autoImplicit false
noncomputable section
namespace w837530.v593690
open w581521 w175273 w175273.w892357
open w299695 (E Le)
open w056784.S (ad v665522 w613781 w857491)
attribute [local irreducible] w299695.E w299695.w731930

theorem w992543 {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : w299695.w524132 Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .v570375
  have n1 : Le 0 Q 1 := .v952775
  have w570428 : Le 0 Q 2 := .v952775
  have w809400 : Le 0 Q 4 := .v952775
  have w040329 : Le 2 Q x := (ad (v665522 (A hr) (A hr)) n1).v558824 hx
  have cg : Le 9 Q z := ((v665522 (v665522 (A hi).v576702 (w613781 (v665522 w809400 (A hM)) (v665522 w040329 (A hi)))) (w613781 (w613781 (A hM) (A h1)) (A h1))).v558824 hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (v665522 (ad w570428 (A he)) (v665522 (v665522 c2 c2) (v665522 c2 c2))) (v665522 (ad (v665522 w570428 (A hc)) w570428) (v665522 (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((w857491 _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (w299695.w938564 hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((v665522 (ad ((v665522 (A le_rfl) (A le_rfl)).v558824 hw) n1)
    (v665522 (A hK) (v665522 (w613781 (A hi) w040329) cg))).mono (by norm_num)))⟩
  ring

theorem w876437 (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (w166225 : w093973) (fx : w299695.w409063) (w057762 : w810138.N.w679189) (w656176 : w056784.w638137) (ms : w228282.w357124)
    (w085240 : w399838.K.w061500) : w516950 := by
  intro F S w322294 cn g M lv ⟨r, 𝔲, D, B⟩ f R w785716
  have w779923 := w322294.w779923.1
  have w568345 : w056784.v080436 6 g M := lv.mono (by norm_num) le_rfl
  have lt := w576097 w779923 R
  have ft' := w262448 w785716 lt.le
  replace cn : v458626 (w228768 (w228282.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M w568345 _ f _ ft'
  obtain ⟨⟨w785716, f1, f2, -⟩, s1, -, w624511, -⟩ := w785716
  dsimp only at w785716 f1 f2 s1 w624511
  have hg := (w656176 g M w568345).good
  obtain ⟨m1, w066881⟩ := (w656176 g M w568345).pure.1.1.le
  have hR : w299695.w524132 R := s1.1
  have w669257 : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans w785716.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans w785716.2
  have h3 : 3 ∣ M := lv.v177035 three_pos (w299695.w718892 _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := w056784.S.w559944 w057762 ms g M w568345 r R w785716
  obtain ⟨G, g2, hG⟩ := v282031 (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.w441847.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, w228282.w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w987681 (F R) (v481252 γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := w228282.w556393.w709523 a.G.f.w586532 a.l.w057649 a.l.w051665 a.l.w176739 w057762 m.1
    let ⟨δ, u', v'⟩ := (w322294.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := w805401 (m := 0) w779923 (by norm_num) R
  have w087246 : F R ≤ F^[3] R := w805401 (m := 1) w779923 (by norm_num) R
  have w105579 : F (F R) ≤ F^[3] R := w805401 (m := 2) w779923 (by norm_num) R
  have w358612 : F (E 9 (F R)) ≤ F^[3] R := w922984 w779923 (w029068 (m := 1) w779923 (hR.mono lt.le) le_rfl)
  have w862949 : ∀ k ≤ 999, E k R ≤ F R := fun k l => w029068 (m := 0) w779923 hR le_rfl l
  have up : E 1 (F^[3] R) ≤ w399838.w733626 F R := (w029068 w779923 (hR.mono q0) le_rfl).trans (w805401 (n := 99) w779923 (by norm_num) R)
  have w224354 := (w322294.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans w785716.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, w823203⟩ := w228282.w556393.w677788 a.G a.l D hR g1 r1
    have c := ((w862949 9 (by norm_num)).trans w087246).trans ((w299695.w633640 1 _).trans up)
    have w253539 : B.D.y₀ ∈ B.D.X := N.w082629.w253539
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, w175273.L.w105584 ⟨t1.1, w253539⟩, fun _ _ _ _ => trivial, L.w889875⟩, ⟨w228282.w622667 t2 c, 1,
      le_trans (by omega) ((w299695.w633640 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := w823203.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, w175273.L.w105584 ⟨v.1, m.2⟩, L.w889875⟩, Prod.ext w (w765056 _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨w228282.w893910 a.G a.l (w228282.w822929 a.l u) w.1.1, v568754.w893910 x₀.lv v (w175273.L.w579889 w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, w610743⟩ := w312980 (b := F R) x₀ ms (fun y q => w807692 a w057762 w085240 g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (w322294.red _ _ (w899648 w624511 (lt.le.trans (w299695.w633640 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => w992543 (i := Fintype.card (w810138.w529675 g M)) (x := Fintype.card (w228282.w570889 r)) (hR.mono q0)
    (w785716.2.trans q0) (s1.2.1.1.trans q0) (w624511.2.1.1.trans q0) ((m1.trans w785716.1).trans q0)
    (le_trans (by simpa [two_mul] using w066881.trans w785716.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (w862949 29 (by norm_num))).trans w087246) w358612 w105579 (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(w342260 a x₀ hg hb w749342 l1 red hG w610743).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have w743629 := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, w042049⟩, -⟩, w182631⟩ := w056784.S.w446853 fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (w283463 a x₀ hg hb w749342 l1 red hG w610743 w166225 cn D (fun i => (f2 i).trans_lt lt) (by omega) w743629.1 h2) c
  rw [Fintype.card_fun (α := w228282.w570889 r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((w299695.w747705.v815322 fx f.model w743629).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (w224354.trans w087246)))).2.trans up), w042049⟩, fun _ => trivial⟩, w182631⟩
end w837530.v593690
