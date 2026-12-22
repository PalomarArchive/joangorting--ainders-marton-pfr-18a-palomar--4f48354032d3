module

public import MartonPFR.CertKL.Step0
public import MartonPFR.CertKL.Step1
public import MartonPFR.CertKL.Step2
public import MartonPFR.CertKL.Step3
public import MartonPFR.CertKL.Step4
public import MartonPFR.CertKL.Step5
public import MartonPFR.CertKL.Step6
public import MartonPFR.CertKL.Step7
public import MartonPFR.CertKL.Step8
public import MartonPFR.CertKL.Step9
public import MartonPFR.CertKL.Step10
public import MartonPFR.CertKL.Step11
public import MartonPFR.CertKL.Step12
public import MartonPFR.CertKL.Step13
public import MartonPFR.CertKL.Step14
public import MartonPFR.CertKL.Step15
public import MartonPFR.CertKL.Step16
public import MartonPFR.CertKL.Step17
public import MartonPFR.CertKL.Step18
public import MartonPFR.CertKL.Step19
public import MartonPFR.CertKL.Step20
public import MartonPFR.CertKL.Step21
public import MartonPFR.CertKL.Step22
public import MartonPFR.CertKL.Step23
public import MartonPFR.CertKL.Step24
public import MartonPFR.CertKL.Step25
public import MartonPFR.CertKL.Step26
public import MartonPFR.CertKL.Step27
public import MartonPFR.CertKL.Step28
public import MartonPFR.CertKL.Step29
public import MartonPFR.CertKL.Step30
public import MartonPFR.CertKL.Step31
public import MartonPFR.CertKL.Step32
public import MartonPFR.CertKL.Step33
public import MartonPFR.CertKL.Step34
public import MartonPFR.CertKL.Step35
public import MartonPFR.CertKL.Step36
public import MartonPFR.CertKL.Step37
public import MartonPFR.CertKL.Step38
public import MartonPFR.CertKL.Step39
public import MartonPFR.CertKL.Step40
public import MartonPFR.CertKL.Step41
public import MartonPFR.CertKL.Step42
public import MartonPFR.CertKL.Step43
public import MartonPFR.CertKL.Step44
public import MartonPFR.CertKL.Step45
public import MartonPFR.CertKL.Step46
public import MartonPFR.CertKL.Step47
public import MartonPFR.CertKL.Step48
public import MartonPFR.CertKL.Step49
public import MartonPFR.CertKL.Step50
public import MartonPFR.CertKL.Step51
public import MartonPFR.CertKL.Step52
public import MartonPFR.CertKL.Step53
public import MartonPFR.CertKL.Step54
public import MartonPFR.CertKL.Step55
public import MartonPFR.CertKL.Step56

open Convexity
open scoped Classical

@[expose] public section

namespace MartonPFR.CertKL
open MartonPFR.Certificate

set_option maxRecDepth 8192

theorem universal_kl_final
    (hcurve : ∀ {β : ℝ}, UniversalKL β → ∀ (G : Type) [Fintype G] [AddCommGroup G] [Module (ZMod 2) G]
      (P : StdSimplex ℝ G) (j : Fin klCurve.size),
      KLCyclicLicense P (max 1 (β / klTrial.value) * (klCurve[j].a / (klCurve[j].den : ℝ)))
        (max 1 (β / klTrial.value) * (klCurve[j].b / (klCurve[j].den : ℝ)))) :
    UniversalKL ((15915751 : ℝ) / 4000000) := by
  have h0 : UniversalKL Step0.cap.value := elementary_universal_kl.mono (by norm_num [Step0.cap, KLCap.value])
  have r0 : UniversalKL Step0.result.value := Step0.advance h0 hcurve
  have h1 : UniversalKL Step1.cap.value := r0.mono (by norm_num [Step0.result, Step1.cap, KLCap.value])
  have r1 : UniversalKL Step1.result.value := Step1.advance h1 hcurve
  have h2 : UniversalKL Step2.cap.value := r1.mono (by norm_num [Step1.result, Step2.cap, KLCap.value])
  have r2 : UniversalKL Step2.result.value := Step2.advance h2 hcurve
  have h3 : UniversalKL Step3.cap.value := r2.mono (by norm_num [Step2.result, Step3.cap, KLCap.value])
  have r3 : UniversalKL Step3.result.value := Step3.advance h3 hcurve
  have h4 : UniversalKL Step4.cap.value := r3.mono (by norm_num [Step3.result, Step4.cap, KLCap.value])
  have r4 : UniversalKL Step4.result.value := Step4.advance h4 hcurve
  have h5 : UniversalKL Step5.cap.value := r4.mono (by norm_num [Step4.result, Step5.cap, KLCap.value])
  have r5 : UniversalKL Step5.result.value := Step5.advance h5 hcurve
  have h6 : UniversalKL Step6.cap.value := r5.mono (by norm_num [Step5.result, Step6.cap, KLCap.value])
  have r6 : UniversalKL Step6.result.value := Step6.advance h6 hcurve
  have h7 : UniversalKL Step7.cap.value := r6.mono (by norm_num [Step6.result, Step7.cap, KLCap.value])
  have r7 : UniversalKL Step7.result.value := Step7.advance h7 hcurve
  have h8 : UniversalKL Step8.cap.value := r7.mono (by norm_num [Step7.result, Step8.cap, KLCap.value])
  have r8 : UniversalKL Step8.result.value := Step8.advance h8 hcurve
  have h9 : UniversalKL Step9.cap.value := r8.mono (by norm_num [Step8.result, Step9.cap, KLCap.value])
  have r9 : UniversalKL Step9.result.value := Step9.advance h9 hcurve
  have h10 : UniversalKL Step10.cap.value := r9.mono (by norm_num [Step9.result, Step10.cap, KLCap.value])
  have r10 : UniversalKL Step10.result.value := Step10.advance h10 hcurve
  have h11 : UniversalKL Step11.cap.value := r10.mono (by norm_num [Step10.result, Step11.cap, KLCap.value])
  have r11 : UniversalKL Step11.result.value := Step11.advance h11 hcurve
  have h12 : UniversalKL Step12.cap.value := r11.mono (by norm_num [Step11.result, Step12.cap, KLCap.value])
  have r12 : UniversalKL Step12.result.value := Step12.advance h12 hcurve
  have h13 : UniversalKL Step13.cap.value := r12.mono (by norm_num [Step12.result, Step13.cap, KLCap.value])
  have r13 : UniversalKL Step13.result.value := Step13.advance h13 hcurve
  have h14 : UniversalKL Step14.cap.value := r13.mono (by norm_num [Step13.result, Step14.cap, KLCap.value])
  have r14 : UniversalKL Step14.result.value := Step14.advance h14 hcurve
  have h15 : UniversalKL Step15.cap.value := r14.mono (by norm_num [Step14.result, Step15.cap, KLCap.value])
  have r15 : UniversalKL Step15.result.value := Step15.advance h15 hcurve
  have h16 : UniversalKL Step16.cap.value := r15.mono (by norm_num [Step15.result, Step16.cap, KLCap.value])
  have r16 : UniversalKL Step16.result.value := Step16.advance h16 hcurve
  have h17 : UniversalKL Step17.cap.value := r16.mono (by norm_num [Step16.result, Step17.cap, KLCap.value])
  have r17 : UniversalKL Step17.result.value := Step17.advance h17 hcurve
  have h18 : UniversalKL Step18.cap.value := r17.mono (by norm_num [Step17.result, Step18.cap, KLCap.value])
  have r18 : UniversalKL Step18.result.value := Step18.advance h18 hcurve
  have h19 : UniversalKL Step19.cap.value := r18.mono (by norm_num [Step18.result, Step19.cap, KLCap.value])
  have r19 : UniversalKL Step19.result.value := Step19.advance h19 hcurve
  have h20 : UniversalKL Step20.cap.value := r19.mono (by norm_num [Step19.result, Step20.cap, KLCap.value])
  have r20 : UniversalKL Step20.result.value := Step20.advance h20 hcurve
  have h21 : UniversalKL Step21.cap.value := r20.mono (by norm_num [Step20.result, Step21.cap, KLCap.value])
  have r21 : UniversalKL Step21.result.value := Step21.advance h21 hcurve
  have h22 : UniversalKL Step22.cap.value := r21.mono (by norm_num [Step21.result, Step22.cap, KLCap.value])
  have r22 : UniversalKL Step22.result.value := Step22.advance h22 hcurve
  have h23 : UniversalKL Step23.cap.value := r22.mono (by norm_num [Step22.result, Step23.cap, KLCap.value])
  have r23 : UniversalKL Step23.result.value := Step23.advance h23 hcurve
  have h24 : UniversalKL Step24.cap.value := r23.mono (by norm_num [Step23.result, Step24.cap, KLCap.value])
  have r24 : UniversalKL Step24.result.value := Step24.advance h24 hcurve
  have h25 : UniversalKL Step25.cap.value := r24.mono (by norm_num [Step24.result, Step25.cap, KLCap.value])
  have r25 : UniversalKL Step25.result.value := Step25.advance h25 hcurve
  have h26 : UniversalKL Step26.cap.value := r25.mono (by norm_num [Step25.result, Step26.cap, KLCap.value])
  have r26 : UniversalKL Step26.result.value := Step26.advance h26 hcurve
  have h27 : UniversalKL Step27.cap.value := r26.mono (by norm_num [Step26.result, Step27.cap, KLCap.value])
  have r27 : UniversalKL Step27.result.value := Step27.advance h27 hcurve
  have h28 : UniversalKL Step28.cap.value := r27.mono (by norm_num [Step27.result, Step28.cap, KLCap.value])
  have r28 : UniversalKL Step28.result.value := Step28.advance h28 hcurve
  have h29 : UniversalKL Step29.cap.value := r28.mono (by norm_num [Step28.result, Step29.cap, KLCap.value])
  have r29 : UniversalKL Step29.result.value := Step29.advance h29 hcurve
  have h30 : UniversalKL Step30.cap.value := r29.mono (by norm_num [Step29.result, Step30.cap, KLCap.value])
  have r30 : UniversalKL Step30.result.value := Step30.advance h30 hcurve
  have h31 : UniversalKL Step31.cap.value := r30.mono (by norm_num [Step30.result, Step31.cap, KLCap.value])
  have r31 : UniversalKL Step31.result.value := Step31.advance h31 hcurve
  have h32 : UniversalKL Step32.cap.value := r31.mono (by norm_num [Step31.result, Step32.cap, KLCap.value])
  have r32 : UniversalKL Step32.result.value := Step32.advance h32 hcurve
  have h33 : UniversalKL Step33.cap.value := r32.mono (by norm_num [Step32.result, Step33.cap, KLCap.value])
  have r33 : UniversalKL Step33.result.value := Step33.advance h33 hcurve
  have h34 : UniversalKL Step34.cap.value := r33.mono (by norm_num [Step33.result, Step34.cap, KLCap.value])
  have r34 : UniversalKL Step34.result.value := Step34.advance h34 hcurve
  have h35 : UniversalKL Step35.cap.value := r34.mono (by norm_num [Step34.result, Step35.cap, KLCap.value])
  have r35 : UniversalKL Step35.result.value := Step35.advance h35 hcurve
  have h36 : UniversalKL Step36.cap.value := r35.mono (by norm_num [Step35.result, Step36.cap, KLCap.value])
  have r36 : UniversalKL Step36.result.value := Step36.advance h36 hcurve
  have h37 : UniversalKL Step37.cap.value := r36.mono (by norm_num [Step36.result, Step37.cap, KLCap.value])
  have r37 : UniversalKL Step37.result.value := Step37.advance h37 hcurve
  have h38 : UniversalKL Step38.cap.value := r37.mono (by norm_num [Step37.result, Step38.cap, KLCap.value])
  have r38 : UniversalKL Step38.result.value := Step38.advance h38 hcurve
  have h39 : UniversalKL Step39.cap.value := r38.mono (by norm_num [Step38.result, Step39.cap, KLCap.value])
  have r39 : UniversalKL Step39.result.value := Step39.advance h39 hcurve
  have h40 : UniversalKL Step40.cap.value := r39.mono (by norm_num [Step39.result, Step40.cap, KLCap.value])
  have r40 : UniversalKL Step40.result.value := Step40.advance h40 hcurve
  have h41 : UniversalKL Step41.cap.value := r40.mono (by norm_num [Step40.result, Step41.cap, KLCap.value])
  have r41 : UniversalKL Step41.result.value := Step41.advance h41 hcurve
  have h42 : UniversalKL Step42.cap.value := r41.mono (by norm_num [Step41.result, Step42.cap, KLCap.value])
  have r42 : UniversalKL Step42.result.value := Step42.advance h42 hcurve
  have h43 : UniversalKL Step43.cap.value := r42.mono (by norm_num [Step42.result, Step43.cap, KLCap.value])
  have r43 : UniversalKL Step43.result.value := Step43.advance h43 hcurve
  have h44 : UniversalKL Step44.cap.value := r43.mono (by norm_num [Step43.result, Step44.cap, KLCap.value])
  have r44 : UniversalKL Step44.result.value := Step44.advance h44 hcurve
  have h45 : UniversalKL Step45.cap.value := r44.mono (by norm_num [Step44.result, Step45.cap, KLCap.value])
  have r45 : UniversalKL Step45.result.value := Step45.advance h45 hcurve
  have h46 : UniversalKL Step46.cap.value := r45.mono (by norm_num [Step45.result, Step46.cap, KLCap.value])
  have r46 : UniversalKL Step46.result.value := Step46.advance h46 hcurve
  have h47 : UniversalKL Step47.cap.value := r46.mono (by norm_num [Step46.result, Step47.cap, KLCap.value])
  have r47 : UniversalKL Step47.result.value := Step47.advance h47 hcurve
  have h48 : UniversalKL Step48.cap.value := r47.mono (by norm_num [Step47.result, Step48.cap, KLCap.value])
  have r48 : UniversalKL Step48.result.value := Step48.advance h48 hcurve
  have h49 : UniversalKL Step49.cap.value := r48.mono (by norm_num [Step48.result, Step49.cap, KLCap.value])
  have r49 : UniversalKL Step49.result.value := Step49.advance h49 hcurve
  have h50 : UniversalKL Step50.cap.value := r49.mono (by norm_num [Step49.result, Step50.cap, KLCap.value])
  have r50 : UniversalKL Step50.result.value := Step50.advance h50 hcurve
  have h51 : UniversalKL Step51.cap.value := r50.mono (by norm_num [Step50.result, Step51.cap, KLCap.value])
  have r51 : UniversalKL Step51.result.value := Step51.advance h51 hcurve
  have h52 : UniversalKL Step52.cap.value := r51.mono (by norm_num [Step51.result, Step52.cap, KLCap.value])
  have r52 : UniversalKL Step52.result.value := Step52.advance h52 hcurve
  have h53 : UniversalKL Step53.cap.value := r52.mono (by norm_num [Step52.result, Step53.cap, KLCap.value])
  have r53 : UniversalKL Step53.result.value := Step53.advance h53 hcurve
  have h54 : UniversalKL Step54.cap.value := r53.mono (by norm_num [Step53.result, Step54.cap, KLCap.value])
  have r54 : UniversalKL Step54.result.value := Step54.advance h54 hcurve
  have h55 : UniversalKL Step55.cap.value := r54.mono (by norm_num [Step54.result, Step55.cap, KLCap.value])
  have r55 : UniversalKL Step55.result.value := Step55.advance h55 hcurve
  have h56 : UniversalKL Step56.cap.value := r55.mono (by norm_num [Step55.result, Step56.cap, KLCap.value])
  have r56 : UniversalKL Step56.result.value := Step56.advance h56 hcurve
  exact r56.mono (by norm_num [Step56.result, KLCap.value])

end MartonPFR.CertKL
