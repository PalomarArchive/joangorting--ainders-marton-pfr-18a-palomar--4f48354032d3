module

public import MartonPFR.CertInner.Branches0
public import MartonPFR.CertInner.Branches1
public import MartonPFR.CertInner.Branches2
public import MartonPFR.CertInner.Branches3
public import MartonPFR.CertInner.Branches4
public import MartonPFR.CertInner.Branches5
public import MartonPFR.CertInner.Branches6
public import MartonPFR.CertInner.Branches7
public import MartonPFR.CertInner.Branches8
public import MartonPFR.CertInner.Branches9
public import MartonPFR.CertInner.Branches10
public import MartonPFR.CertInner.Branches11
public import MartonPFR.CertInner.Branches12
public import MartonPFR.CertInner.Branches13
public import MartonPFR.CertInner.Branches14
public import MartonPFR.CertInner.Branches15
public import MartonPFR.CertInner.Branches16
public import MartonPFR.CertInner.Branches17
public import MartonPFR.CertInner.Branches18
public import MartonPFR.CertInner.Branches19

open Convexity

@[expose] public section

namespace MartonPFR.CertInner
open MartonPFR.Certificate MartonPFR.CertKL

set_option maxRecDepth 8192

theorem inner_symmetric_rows : SymmetricRows klCurve klTrial.value 16 rhoMax.value := by
  intro T _ _ _ τ ha lic j w F sym
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact Group0.branch_0 τ ha lic w F sym
  | 1, _ => exact Group0.branch_1 τ ha lic w F sym
  | 2, _ => exact Group0.branch_2 τ ha lic w F sym
  | 3, _ => exact Group0.branch_3 τ ha lic w F sym
  | 4, _ => exact Group0.branch_4 τ ha lic w F sym
  | 5, _ => exact Group0.branch_5 τ ha lic w F sym
  | 6, _ => exact Group0.branch_6 τ ha lic w F sym
  | 7, _ => exact Group0.branch_7 τ ha lic w F sym
  | 8, _ => exact Group1.branch_8 τ ha lic w F sym
  | 9, _ => exact Group1.branch_9 τ ha lic w F sym
  | 10, _ => exact Group1.branch_10 τ ha lic w F sym
  | 11, _ => exact Group1.branch_11 τ ha lic w F sym
  | 12, _ => exact Group1.branch_12 τ ha lic w F sym
  | 13, _ => exact Group1.branch_13 τ ha lic w F sym
  | 14, _ => exact Group1.branch_14 τ ha lic w F sym
  | 15, _ => exact Group1.branch_15 τ ha lic w F sym
  | 16, _ => exact Group2.branch_16 τ ha lic w F sym
  | 17, _ => exact Group2.branch_17 τ ha lic w F sym
  | 18, _ => exact Group2.branch_18 τ ha lic w F sym
  | 19, _ => exact Group2.branch_19 τ ha lic w F sym
  | 20, _ => exact Group2.branch_20 τ ha lic w F sym
  | 21, _ => exact Group2.branch_21 τ ha lic w F sym
  | 22, _ => exact Group2.branch_22 τ ha lic w F sym
  | 23, _ => exact Group2.branch_23 τ ha lic w F sym
  | 24, _ => exact Group3.branch_24 τ ha lic w F sym
  | 25, _ => exact Group3.branch_25 τ ha lic w F sym
  | 26, _ => exact Group3.branch_26 τ ha lic w F sym
  | 27, _ => exact Group3.branch_27 τ ha lic w F sym
  | 28, _ => exact Group3.branch_28 τ ha lic w F sym
  | 29, _ => exact Group3.branch_29 τ ha lic w F sym
  | 30, _ => exact Group3.branch_30 τ ha lic w F sym
  | 31, _ => exact Group3.branch_31 τ ha lic w F sym
  | 32, _ => exact Group4.branch_32 τ ha lic w F sym
  | 33, _ => exact Group4.branch_33 τ ha lic w F sym
  | 34, _ => exact Group4.branch_34 τ ha lic w F sym
  | 35, _ => exact Group4.branch_35 τ ha lic w F sym
  | 36, _ => exact Group4.branch_36 τ ha lic w F sym
  | 37, _ => exact Group4.branch_37 τ ha lic w F sym
  | 38, _ => exact Group4.branch_38 τ ha lic w F sym
  | 39, _ => exact Group4.branch_39 τ ha lic w F sym
  | 40, _ => exact Group5.branch_40 τ ha lic w F sym
  | 41, _ => exact Group5.branch_41 τ ha lic w F sym
  | 42, _ => exact Group5.branch_42 τ ha lic w F sym
  | 43, _ => exact Group5.branch_43 τ ha lic w F sym
  | 44, _ => exact Group5.branch_44 τ ha lic w F sym
  | 45, _ => exact Group5.branch_45 τ ha lic w F sym
  | 46, _ => exact Group5.branch_46 τ ha lic w F sym
  | 47, _ => exact Group5.branch_47 τ ha lic w F sym
  | 48, _ => exact Group6.branch_48 τ ha lic w F sym
  | 49, _ => exact Group6.branch_49 τ ha lic w F sym
  | 50, _ => exact Group6.branch_50 τ ha lic w F sym
  | 51, _ => exact Group6.branch_51 τ ha lic w F sym
  | 52, _ => exact Group6.branch_52 τ ha lic w F sym
  | 53, _ => exact Group6.branch_53 τ ha lic w F sym
  | 54, _ => exact Group6.branch_54 τ ha lic w F sym
  | 55, _ => exact Group6.branch_55 τ ha lic w F sym
  | 56, _ => exact Group7.branch_56 τ ha lic w F sym
  | 57, _ => exact Group7.branch_57 τ ha lic w F sym
  | 58, _ => exact Group7.branch_58 τ ha lic w F sym
  | 59, _ => exact Group7.branch_59 τ ha lic w F sym
  | 60, _ => exact Group7.branch_60 τ ha lic w F sym
  | 61, _ => exact Group7.branch_61 τ ha lic w F sym
  | 62, _ => exact Group7.branch_62 τ ha lic w F sym
  | 63, _ => exact Group7.branch_63 τ ha lic w F sym
  | 64, _ => exact Group8.branch_64 τ ha lic w F sym
  | 65, _ => exact Group8.branch_65 τ ha lic w F sym
  | 66, _ => exact Group8.branch_66 τ ha lic w F sym
  | 67, _ => exact Group8.branch_67 τ ha lic w F sym
  | 68, _ => exact Group8.branch_68 τ ha lic w F sym
  | 69, _ => exact Group8.branch_69 τ ha lic w F sym
  | 70, _ => exact Group8.branch_70 τ ha lic w F sym
  | 71, _ => exact Group8.branch_71 τ ha lic w F sym
  | 72, _ => exact Group9.branch_72 τ ha lic w F sym
  | 73, _ => exact Group9.branch_73 τ ha lic w F sym
  | 74, _ => exact Group9.branch_74 τ ha lic w F sym
  | 75, _ => exact Group9.branch_75 τ ha lic w F sym
  | 76, _ => exact Group9.branch_76 τ ha lic w F sym
  | 77, _ => exact Group9.branch_77 τ ha lic w F sym
  | 78, _ => exact Group9.branch_78 τ ha lic w F sym
  | 79, _ => exact Group9.branch_79 τ ha lic w F sym
  | 80, _ => exact Group10.branch_80 τ ha lic w F sym
  | 81, _ => exact Group10.branch_81 τ ha lic w F sym
  | 82, _ => exact Group10.branch_82 τ ha lic w F sym
  | 83, _ => exact Group10.branch_83 τ ha lic w F sym
  | 84, _ => exact Group10.branch_84 τ ha lic w F sym
  | 85, _ => exact Group10.branch_85 τ ha lic w F sym
  | 86, _ => exact Group10.branch_86 τ ha lic w F sym
  | 87, _ => exact Group10.branch_87 τ ha lic w F sym
  | 88, _ => exact Group11.branch_88 τ ha lic w F sym
  | 89, _ => exact Group11.branch_89 τ ha lic w F sym
  | 90, _ => exact Group11.branch_90 τ ha lic w F sym
  | 91, _ => exact Group11.branch_91 τ ha lic w F sym
  | 92, _ => exact Group11.branch_92 τ ha lic w F sym
  | 93, _ => exact Group11.branch_93 τ ha lic w F sym
  | 94, _ => exact Group11.branch_94 τ ha lic w F sym
  | 95, _ => exact Group11.branch_95 τ ha lic w F sym
  | 96, _ => exact Group12.branch_96 τ ha lic w F sym
  | 97, _ => exact Group12.branch_97 τ ha lic w F sym
  | 98, _ => exact Group12.branch_98 τ ha lic w F sym
  | 99, _ => exact Group12.branch_99 τ ha lic w F sym
  | 100, _ => exact Group12.branch_100 τ ha lic w F sym
  | 101, _ => exact Group12.branch_101 τ ha lic w F sym
  | 102, _ => exact Group12.branch_102 τ ha lic w F sym
  | 103, _ => exact Group12.branch_103 τ ha lic w F sym
  | 104, _ => exact Group13.branch_104 τ ha lic w F sym
  | 105, _ => exact Group13.branch_105 τ ha lic w F sym
  | 106, _ => exact Group13.branch_106 τ ha lic w F sym
  | 107, _ => exact Group13.branch_107 τ ha lic w F sym
  | 108, _ => exact Group13.branch_108 τ ha lic w F sym
  | 109, _ => exact Group13.branch_109 τ ha lic w F sym
  | 110, _ => exact Group13.branch_110 τ ha lic w F sym
  | 111, _ => exact Group13.branch_111 τ ha lic w F sym
  | 112, _ => exact Group14.branch_112 τ ha lic w F sym
  | 113, _ => exact Group14.branch_113 τ ha lic w F sym
  | 114, _ => exact Group14.branch_114 τ ha lic w F sym
  | 115, _ => exact Group14.branch_115 τ ha lic w F sym
  | 116, _ => exact Group14.branch_116 τ ha lic w F sym
  | 117, _ => exact Group14.branch_117 τ ha lic w F sym
  | 118, _ => exact Group14.branch_118 τ ha lic w F sym
  | 119, _ => exact Group14.branch_119 τ ha lic w F sym
  | 120, _ => exact Group15.branch_120 τ ha lic w F sym
  | 121, _ => exact Group15.branch_121 τ ha lic w F sym
  | 122, _ => exact Group15.branch_122 τ ha lic w F sym
  | 123, _ => exact Group15.branch_123 τ ha lic w F sym
  | 124, _ => exact Group15.branch_124 τ ha lic w F sym
  | 125, _ => exact Group15.branch_125 τ ha lic w F sym
  | 126, _ => exact Group15.branch_126 τ ha lic w F sym
  | 127, _ => exact Group15.branch_127 τ ha lic w F sym
  | 128, _ => exact Group16.branch_128 τ ha lic w F sym
  | 129, _ => exact Group16.branch_129 τ ha lic w F sym
  | 130, _ => exact Group16.branch_130 τ ha lic w F sym
  | 131, _ => exact Group16.branch_131 τ ha lic w F sym
  | 132, _ => exact Group16.branch_132 τ ha lic w F sym
  | 133, _ => exact Group16.branch_133 τ ha lic w F sym
  | 134, _ => exact Group16.branch_134 τ ha lic w F sym
  | 135, _ => exact Group16.branch_135 τ ha lic w F sym
  | 136, _ => exact Group17.branch_136 τ ha lic w F sym
  | 137, _ => exact Group17.branch_137 τ ha lic w F sym
  | 138, _ => exact Group17.branch_138 τ ha lic w F sym
  | 139, _ => exact Group17.branch_139 τ ha lic w F sym
  | 140, _ => exact Group17.branch_140 τ ha lic w F sym
  | 141, _ => exact Group17.branch_141 τ ha lic w F sym
  | 142, _ => exact Group17.branch_142 τ ha lic w F sym
  | 143, _ => exact Group17.branch_143 τ ha lic w F sym
  | 144, _ => exact Group18.branch_144 τ ha lic w F sym
  | 145, _ => exact Group18.branch_145 τ ha lic w F sym
  | 146, _ => exact Group18.branch_146 τ ha lic w F sym
  | 147, _ => exact Group18.branch_147 τ ha lic w F sym
  | 148, _ => exact Group18.branch_148 τ ha lic w F sym
  | 149, _ => exact Group18.branch_149 τ ha lic w F sym
  | 150, _ => exact Group18.branch_150 τ ha lic w F sym
  | 151, _ => exact Group18.branch_151 τ ha lic w F sym
  | 152, _ => exact Group19.branch_152 τ ha lic w F sym
  | 153, _ => exact Group19.branch_153 τ ha lic w F sym
  | 154, _ => exact Group19.branch_154 τ ha lic w F sym
  | 155, _ => exact Group19.branch_155 τ ha lic w F sym
  | 156, _ => exact Group19.branch_156 τ ha lic w F sym
  | 157, _ => exact Group19.branch_157 τ ha lic w F sym
  | 158, _ => exact Group19.branch_158 τ ha lic w F sym
  | _ + 159, hj => exact False.elim (by have hsz : klCurve.size = 159 := rfl; omega)

theorem pure_kl_curve_licensed :
    ∀ {β : ℝ}, UniversalKL β →
      ∀ (G : Type) [Fintype G] [AddCommGroup G] [Module (ZMod 2) G] (P : StdSimplex ℝ G)
        (j : Fin klCurve.size),
        KLCyclicLicense P (max 1 (β / klTrial.value) * (klCurve[j].a / (klCurve[j].den : ℝ)))
          (max 1 (β / klTrial.value) * (klCurve[j].b / (klCurve[j].den : ℝ))) := by
  apply close_pure_kl_curve klCurve (base := klTrial.value) (ρ := rhoMax.value)
  · norm_num [klTrial, KLCap.value]
  · norm_num [rhoMax, KLCap.value]
  · norm_num [rhoMax, KLCap.value]
  · intro j
    have h : ∀ i : Fin klCurve.size, klCurve[i].den ≤ klCurve[i].a ∧ 0 < klCurve[i].den := by decide +kernel
    obtain ⟨hl, hd⟩ := h j
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    simpa only [one_mul] using (show (klCurve[j].den : ℝ) ≤ klCurve[j].a by exact_mod_cast hl)
  · intro j
    have h : ∀ i : Fin klCurve.size, klCurve[i].den ≤ klCurve[i].b ∧ 0 < klCurve[i].den := by decide +kernel
    obtain ⟨hl, hd⟩ := h j
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    simpa only [one_mul] using (show (klCurve[j].den : ℝ) ≤ klCurve[j].b by exact_mod_cast hl)
  · exact inner_symmetric_rows

end MartonPFR.CertInner
